import {
    eventSource,
    event_types,
    chat,
    chat_metadata,
    characters,
    this_chid,
    name1,
    is_send_press,
    setExtensionPrompt,
    extension_prompt_types,
    extension_prompt_roles,
    saveChatConditional,
    saveSettingsDebounced,
    syncMesToSwipe,
    messageFormatting,
    getCurrentChatId,
    addCopyToCodeBlocks,
    deleteMessage,
    setCharacterName,
} from '../../../../script.js';
import { extension_settings, saveMetadataDebounced } from '../../../extensions.js';
import { selected_group, openGroupId, groups, editGroup, is_group_generating } from '../../../group-chats.js';
import { user_avatar } from '../../../personas.js';
import { getRegexedString, regex_placement } from '../../../extensions/regex/engine.js';
import { ToolManager } from '../../../tool-calling.js';

const MODULE = 'charStateWhisper';
const TOOL_NAME = 'update_character_state';
const PROMPT_KEY_STATE = 'csw_state';
const PROMPT_KEY_WHISPER = 'csw_whisper_note';
/** Snapshot of all states, stored on the message where the state last changed. */
const EXTRA_KEY = 'char_state';
/** Id of the generation that made a state tool call, stored on the tool call message. */
const GEN_KEY = 'csw_gen';
/** Links state tool call messages to the reply that committed their changes (stored on both). */
const LINK_KEY = 'csw_link';
/** State used before any message holds a snapshot. */
const META_BASE_KEY = 'char_state_base';
/** List of admin avatars, stored on the group object. */
const GROUP_ADMIN_KEY = 'char_state_admins';
/** Map of avatar -> name used instead of the card name in this group, stored on the group object. */
const GROUP_NAME_KEY = 'char_name_overrides';

const defaultSettings = {
    stateEnabled: true,
    whisperEnabled: true,
    whisperExplain: true,
    whisperHideFromUser: true,
    statePosition: 'in_chat',
    stateDepth: 1,
    stateRole: extension_prompt_roles.SYSTEM,
    stateHeader: 'Your state',
    panelOpen: false,
};

/**
 * @typedef {{key: string, value: string}} StateEntry
 * @typedef {Record<string, StateEntry[]>} StateSnapshot
 * @typedef {{id: string, name: string, cardName?: string, isPersona?: boolean, isAdmin?: boolean}} Member
 */

/** @type {StateSnapshot|null} Tool edits made during the current generation, committed when the reply arrives. */
let pending = null;
let genType = null;
let expectRecursion = false;
/** Id of the generation in progress; its own tool calls stay visible to it. */
let currentGenId = null;
let generationActive = false;
let cleaning = false;
let cleanupTimer = null;
let activeTab = null;
let regexWarned = false;
let panelDirty = false;

function settings() {
    return extension_settings[MODULE];
}

function clone(value) {
    return structuredClone(value ?? {});
}

function normName(value) {
    return String(value ?? '').replace(/_/g, ' ').replace(/\s+/g, ' ').trim().toLowerCase();
}

function escapeHtml(value) {
    return String(value ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', '\'': '&#39;' })[c]);
}

function isGenerating() {
    // Swipes and regenerations don't set is_send_press, so track generation ourselves too
    return Boolean(generationActive || is_send_press || is_group_generating || $('#mes_stop').css('display') !== 'none');
}

function newId() {
    return Date.now().toString(36) + Math.random().toString(36).slice(2, 10);
}

function hasStateToolCalls(message) {
    const invocations = message?.extra?.tool_invocations;
    return Array.isArray(invocations) && invocations.some(x => x.name === TOOL_NAME);
}

function hasOnlyStateToolCalls(message) {
    const invocations = message?.extra?.tool_invocations;
    return Array.isArray(invocations) && invocations.length > 0 && invocations.every(x => x.name === TOOL_NAME);
}

// ---------------------------------------------------------------------------
// Members and admins
// ---------------------------------------------------------------------------

function personaId() {
    return `persona:${user_avatar}`;
}

function getCurrentGroup() {
    return selected_group ? groups.find(g => g.id === selected_group) : null;
}

function isAdmin(avatar) {
    const group = getCurrentGroup();
    return Boolean(group && Array.isArray(group[GROUP_ADMIN_KEY]) && group[GROUP_ADMIN_KEY].includes(avatar));
}

/**
 * @param {string} avatar
 * @param {object} [group]
 * @returns {string} The group's name override for this member, or an empty string
 */
function getNameOverride(avatar, group = getCurrentGroup()) {
    return String(group?.[GROUP_NAME_KEY]?.[avatar] ?? '').trim();
}

/** @param {{avatar: string, name: string}} character */
function toMember(character) {
    return {
        id: character.avatar,
        name: getNameOverride(character.avatar) || character.name,
        cardName: character.name,
        isAdmin: isAdmin(character.avatar),
    };
}

/** @param {Member} member @returns {string[]} Every name this member answers to */
function memberNames(member) {
    return [member.name, member.cardName].filter(Boolean);
}

/** @returns {Member|null} The character currently generating (or selected in a solo chat) */
function getSpeaker() {
    const character = characters[this_chid];
    return character ? toMember(character) : null;
}

/** @returns {Member[]} Persona first, then every group member (or the solo character) */
function getMembers() {
    /** @type {Member[]} */
    const members = [{ id: personaId(), name: name1, isPersona: true }];
    const group = getCurrentGroup();

    if (group) {
        for (const avatar of group.members) {
            const character = characters.find(x => x.avatar === avatar);
            if (character) {
                members.push(toMember(character));
            }
        }
    } else if (characters[this_chid]) {
        members.push(toMember(characters[this_chid]));
    }

    return members;
}

// ---------------------------------------------------------------------------
// State storage (per message snapshots)
// ---------------------------------------------------------------------------

function findSnapshotIndex(excludeLast = false) {
    const end = chat.length - 1 - (excludeLast ? 1 : 0);
    for (let i = end; i >= 0; i--) {
        if (chat[i]?.extra?.[EXTRA_KEY]) {
            return i;
        }
    }
    return -1;
}

/**
 * Gets the saved state: the snapshot on the newest message that has one, or the chat baseline.
 * @param {boolean} excludeLast Ignore the last message (it is being regenerated by a swipe)
 * @returns {StateSnapshot}
 */
function getCommittedState(excludeLast = false) {
    const index = findSnapshotIndex(excludeLast);
    if (index >= 0) {
        return clone(chat[index].extra[EXTRA_KEY]);
    }
    return clone(chat_metadata?.[META_BASE_KEY]);
}

/** @returns {StateSnapshot} State including edits made during the current generation */
function getEffectiveState() {
    return pending ? clone(pending) : getCommittedState();
}

/**
 * Applies set/delete operations to one member's entry list.
 * @param {StateSnapshot} state
 * @param {string} memberId
 * @param {{op?: string, key?: string, value?: string}[]} operations
 * @returns {string[]} Human-readable results
 */
function applyOperations(state, memberId, operations) {
    const list = Array.isArray(state[memberId]) ? state[memberId] : (state[memberId] = []);
    const results = [];

    for (const operation of operations) {
        const key = String(operation?.key ?? '').trim();
        if (!key) {
            results.push('skipped an operation with an empty key');
            continue;
        }

        const index = list.findIndex(e => e.key.trim().toLowerCase() === key.toLowerCase());
        const kind = String(operation?.op ?? 'set').toLowerCase();

        if (kind === 'delete' || kind === 'remove') {
            if (index >= 0) {
                list.splice(index, 1);
                results.push(`deleted "${key}"`);
            } else {
                results.push(`"${key}" did not exist`);
            }
            continue;
        }

        const value = String(operation?.value ?? '');
        if (index >= 0) {
            list[index].value = value;
        } else {
            list.push({ key, value });
        }
        results.push(`set "${key}" = "${value}"`);
    }

    return results;
}

/**
 * Saves a manual (front end) edit to the newest message, or to the chat baseline if the chat is empty.
 * @param {string} memberId
 * @param {(list: StateEntry[]) => void} mutate
 */
async function commitManualEdit(memberId, mutate) {
    const state = getCommittedState();
    mutate(state[memberId] ??= []);

    if (pending) {
        mutate(pending[memberId] ??= []);
    }

    const lastIndex = chat.length - 1;
    if (lastIndex >= 0) {
        const message = chat[lastIndex];
        message.extra ??= {};
        message.extra[EXTRA_KEY] = state;
        syncMesToSwipe(lastIndex);
        await saveChatConditional();
    } else {
        chat_metadata[META_BASE_KEY] = state;
        saveMetadataDebounced();
    }
}

// ---------------------------------------------------------------------------
// Prompt building
// ---------------------------------------------------------------------------

function formatEntries(list) {
    const entries = (Array.isArray(list) ? list : []).filter(e => e.key?.trim());
    return entries.length ? entries.map(e => `- ${e.key.trim()}: ${e.value}`).join('\n') : '(empty)';
}

/**
 * @param {StateSnapshot} state
 * @param {Member} self The member reading the prompt
 * @returns {string}
 */
function buildStateText(state, self) {
    const header = settings().stateHeader || defaultSettings.stateHeader;
    const parts = [`[${header} (${self.name}):\n${formatEntries(state[self.id])}]`];

    if (self.isAdmin) {
        // Admins see every other member, the user's persona included
        const others = getMembers().filter(m => m.id !== self.id);
        if (others.length) {
            const lines = others.map(m => `${m.name}${m.isPersona ? ' (user)' : ''}:\n${formatEntries(state[m.id])}`);
            parts.push(`[Other members' states. You are the state admin: you can read these and edit them with the ${TOOL_NAME} tool by setting "target" to the member's name.\n${lines.join('\n')}]`);
        }
    } else if (!self.isPersona) {
        // Everyone can read the user's persona state, like the persona description
        const personaEntries = state[personaId()];
        if (Array.isArray(personaEntries) && personaEntries.some(e => e.key?.trim())) {
            parts.push(`[${name1}'s state:\n${formatEntries(personaEntries)}]`);
        }
    }

    if (!self.isPersona && ToolManager.isToolCallingSupported()) {
        const justUpdated = Boolean(currentGenId) && chat.some(m => hasStateToolCalls(m) && m.extra[GEN_KEY] === currentGenId);
        parts.push(justUpdated
            // Follow-up request after a tool call: confirm it and push the model to write its reply
            ? `[Your state change was saved and is shown above. Now continue your reply; do not call ${TOOL_NAME} again unless something else changes.]`
            : `[The state above is already saved. When something in it changes (mood, items, inventory, etc.), record only the change with the ${TOOL_NAME} tool, and write your reply in the same response.]`);
    }

    return parts.join('\n');
}

function buildWhisperNote() {
    const names = getMembers().map(m => m.name).join(', ');
    return '[Whispers and private content: wrap text in <only_Name>…</only_Name> so only that member perceives it, '
        + 'or in <hide_Name>…</hide_Name> to hide it from that member. '
        + 'Use exact member names; separate several names with commas, e.g. <only_Alice,Bob>. '
        + 'This is not only for dialogue: also use it for actions, motions, information or news that a member should not perceive, '
        + 'because they are not present, it happens out of their sight, or your character does not want them to know. '
        + 'For whispers, wrap only the words actually whispered (a sentence, a phrase, even a single word); '
        + 'the visible part, like leaning in, stays outside the tags because others can still see it. '
        + 'Example: *leans in towards Alice* <only_Alice>"Don\'t mention the cake."</only_Alice> '
        + 'Example: <hide_Bob>*slips the letter into her pocket while Bob looks away*</hide_Bob> '
        + `Members: ${names}.]`;
}

function getStatePosition() {
    switch (settings().statePosition) {
        case 'in_prompt': return extension_prompt_types.IN_PROMPT;
        case 'before_prompt': return extension_prompt_types.BEFORE_PROMPT;
        default: return extension_prompt_types.IN_CHAT;
    }
}

function clearPrompts() {
    setExtensionPrompt(PROMPT_KEY_STATE, '', extension_prompt_types.IN_CHAT, 0);
    setExtensionPrompt(PROMPT_KEY_WHISPER, '', extension_prompt_types.IN_PROMPT, 0);
}

function updatePrompts(type) {
    const s = settings();
    const speaker = getSpeaker();
    const self = type === 'impersonate'
        ? { id: personaId(), name: name1, isPersona: true }
        : speaker;

    let stateText = '';
    if (s.stateEnabled && self) {
        const state = pending ? pending : getCommittedState(type === 'swipe');
        stateText = buildStateText(state, self);
    }
    setExtensionPrompt(PROMPT_KEY_STATE, stateText, getStatePosition(), Number(s.stateDepth) || 0, false, Number(s.stateRole) || 0);

    const whisperNote = s.whisperEnabled && s.whisperExplain && selected_group ? buildWhisperNote() : '';
    setExtensionPrompt(PROMPT_KEY_WHISPER, whisperNote, extension_prompt_types.IN_PROMPT, 0, false, extension_prompt_roles.SYSTEM);
}

// ---------------------------------------------------------------------------
// Whispers
// ---------------------------------------------------------------------------

const WHISPER_ANY = /<\/?(?:only|hide)_[^<>\n]+>/i;
const WHISPER_PAIR = /<(only|hide)_([^<>\n]+?)>([\s\S]*?)<\/\1_\2\s*>/gi;
const WHISPER_PAIR_LOOSE = /<(only|hide)_([^<>\n]+?)>([\s\S]*?)<\/\1_[^<>\n]*>/gi;
const WHISPER_UNCLOSED = /<(only|hide)_([^<>\n]+?)>([\s\S]*)$/i;
const WHISPER_STRAY_CLOSE = /<\/(?:only|hide)_[^<>\n]*>/gi;
const WHISPER_OPEN = /<(only|hide)_([^<>\n/]+?)>/gi;
const WHISPER_CLOSE = /<\/(only|hide)_[^<>\n]*>/gi;

/**
 * @param {string} kind 'only' or 'hide'
 * @param {string} names Comma-separated names from the tag
 * @param {string|string[]} viewer Name(s) of whoever the prompt is built for (group name and card name)
 * @param {string} author Name of the message author
 */
function canSee(kind, names, viewer, author) {
    const viewerNames = [].concat(viewer).map(normName).filter(Boolean);
    if (author && viewerNames.includes(normName(author))) {
        return true;
    }
    const named = names.split(',').map(normName).some(n => viewerNames.includes(n));
    return kind.toLowerCase() === 'only' ? named : !named;
}

function filterWhispers(text, viewer, author) {
    let result = text;

    // Paired tags; repeat so nested whispers are handled from the outside in.
    // The loose pass catches closing tags whose names are spelled differently.
    for (const pattern of [WHISPER_PAIR, WHISPER_PAIR_LOOSE]) {
        for (let i = 0; i < 20; i++) {
            const before = result;
            result = result.replace(pattern, (_, kind, names, inner) => canSee(kind, names, viewer, author) ? inner : '');
            if (result === before) break;
        }
    }

    // An unclosed tag hides everything after it
    for (let i = 0; i < 20; i++) {
        const before = result;
        result = result.replace(WHISPER_UNCLOSED, (_, kind, names, inner) => canSee(kind, names, viewer, author) ? inner : '');
        if (result === before) break;
    }

    return result.replace(WHISPER_STRAY_CLOSE, '').replace(/\n{3,}/g, '\n\n').trim();
}

const WHISPER_MASK = '*wshpsh*';

/**
 * Replaces whispers the viewer can't perceive with a placeholder, keeping visible whispers and their tags.
 * @param {string} text
 * @param {string} viewer
 * @param {string} author
 * @returns {string}
 */
function maskWhispers(text, viewer, author) {
    // Fresh regex objects: the callbacks recurse, which would corrupt a shared global regex's state
    const keepOrMask = (match, kind, names, inner) => {
        if (!canSee(kind, names, viewer, author)) {
            return WHISPER_MASK;
        }
        const open = match.slice(0, match.indexOf('>') + 1);
        const close = match.slice(open.length + inner.length);
        return open + maskWhispers(inner, viewer, author) + close;
    };

    let result = text;
    for (const pattern of [WHISPER_PAIR, WHISPER_PAIR_LOOSE]) {
        result = result.replace(new RegExp(pattern.source, 'gi'), keepOrMask);
    }
    return result.replace(new RegExp(WHISPER_UNCLOSED.source, 'i'), keepOrMask);
}

function decorateWhispers(text) {
    return text
        .replace(WHISPER_OPEN, (_, kind, names) => {
            const label = kind.toLowerCase() === 'only' ? '🔒 only' : '🙈 hidden from';
            return `<span class="csw-wtag csw-${kind.toLowerCase()}">${label} ${escapeHtml(names)}</span>`;
        })
        .replace(WHISPER_CLOSE, (_, kind) => `<span class="csw-wtag csw-end">end ${escapeHtml(kind.toLowerCase())}</span>`);
}

/** Re-renders a message so whisper tags show as labels instead of disappearing. */
function renderWhisperMessage(messageId) {
    if (!settings().whisperEnabled) return;
    const id = Number(messageId);
    const message = chat[id];
    if (!message) return;

    const text = message.extra?.display_text ?? message.mes;
    if (typeof text !== 'string' || !WHISPER_ANY.test(text)) return;

    const element = document.querySelector(`#chat .mes[mesid="${id}"] .mes_text`);
    if (!element) return;

    // Whispers not meant for the user show as a placeholder; the edit box still has the raw text
    const shown = settings().whisperHideFromUser ? maskWhispers(text, name1, message.name) : text;
    element.innerHTML = messageFormatting(decorateWhispers(shown), message.name, message.is_system, message.is_user, id);
    // The redraw replaced the decorated text, so restore the code block copy buttons
    addCopyToCodeBlocks($(element).closest('.mes'));
}

function renderAllWhispers() {
    document.querySelectorAll('#chat .mes[mesid]').forEach(el => renderWhisperMessage(Number(el.getAttribute('mesid'))));
}

/** Warns once if an enabled prompt regex removes whisper tags before the filter sees them. */
function checkRegexConflict() {
    if (regexWarned || !settings().whisperEnabled) return;
    try {
        const sample = '<only_Test>x</only_Test>';
        const placements = [regex_placement.AI_OUTPUT, regex_placement.USER_INPUT];
        const broken = placements.some(p => !getRegexedString(sample, p, { isPrompt: true, depth: 0 }).includes('<only_Test>'));
        if (broken) {
            regexWarned = true;
            toastr.warning(
                'An enabled regex script strips whisper tags from the outgoing prompt, so whispers will leak. '
                + 'Exclude them in its find pattern, e.g. <(?!\\!--|\\/?(?:only|hide)_)',
                'Character State & Whispers',
                { timeOut: 20000, extendedTimeOut: 10000 },
            );
        }
    } catch (error) {
        console.debug('[CharState] Regex conflict check failed', error);
    }
}

// ---------------------------------------------------------------------------
// Generation interceptor
// ---------------------------------------------------------------------------

globalThis.charStateWhisperInterceptor = async function (coreChat, _contextSize, _abort, type) {
    try {
        const s = settings();
        const speaker = getSpeaker();
        const viewer = type === 'impersonate' ? name1 : (speaker ? memberNames(speaker) : null);

        if (s.whisperEnabled && viewer) {
            for (const message of coreChat) {
                if (typeof message?.mes === 'string' && WHISPER_ANY.test(message.mes)) {
                    message.mes = filterWhispers(message.mes, viewer, message.name);
                }
            }
        }

        // Past state tool calls are left out: the current state is already in the prompt.
        // Calls from this generation stay, so the model sees the result of what it just did.
        for (let i = coreChat.length - 1; i >= 0; i--) {
            const message = coreChat[i];
            if (!hasStateToolCalls(message)) continue;
            if (currentGenId && message.extra[GEN_KEY] === currentGenId) continue;

            const rest = message.extra.tool_invocations.filter(x => x.name !== TOOL_NAME);
            if (rest.length === 0) {
                coreChat.splice(i, 1);
            } else {
                coreChat[i] = { ...message, extra: { ...message.extra, tool_invocations: rest } };
            }
        }

        updatePrompts(type);
    } catch (error) {
        console.error('[CharState] Interceptor failed', error);
    }
};

// ---------------------------------------------------------------------------
// Tool
// ---------------------------------------------------------------------------

function registerTool() {
    ToolManager.registerFunctionTool({
        name: TOOL_NAME,
        displayName: 'Update Character State',
        description: 'Edit your persistent character state: a free-form list of key/value fields such as mood, items, inventory, injuries, relationships or goals. '
            + 'Use "set" to add or change a field and "delete" to remove it. Values are plain text. '
            + 'You can only edit your own state, unless you are the state admin, who may edit any member by setting "target".',
        parameters: Object.freeze({
            $schema: 'http://json-schema.org/draft-04/schema#',
            type: 'object',
            properties: {
                operations: {
                    type: 'array',
                    description: 'Changes to apply, in order.',
                    items: {
                        type: 'object',
                        properties: {
                            op: { type: 'string', enum: ['set', 'delete'], description: '"set" adds or replaces a field, "delete" removes it.' },
                            key: { type: 'string', description: 'Field name, e.g. "mood" or "inventory".' },
                            value: { type: 'string', description: 'New plain-text value (for "set").' },
                        },
                        required: ['op', 'key'],
                    },
                },
                target: {
                    type: 'string',
                    description: 'State admin only: card name of the member (or the user\'s name) whose state to edit. Omit to edit your own state.',
                },
            },
            required: ['operations'],
        }),
        action: toolAction,
        formatMessage: () => '',
        shouldRegister: () => Boolean(settings().stateEnabled && getSpeaker()),
        stealth: false,
    });
}

async function toolAction(args) {
    if (typeof args === 'string') {
        try { args = JSON.parse(args); } catch { /* keep as is */ }
    }

    const speaker = getSpeaker();
    if (!speaker) {
        return 'Error: no character is currently speaking.';
    }

    let target = { id: speaker.id, name: speaker.name };
    const requested = String(args?.target ?? '').trim();

    const isNamed = (/** @type {Member} */ m) => memberNames(m).some(n => normName(n) === normName(requested));

    if (requested && !isNamed(speaker)) {
        if (!speaker.isAdmin) {
            return 'Error: you can only edit your own state. Only the state admin may set "target".';
        }
        const members = getMembers();
        const match = members.find(isNamed)
            ?? (['user', '{{user}}', 'persona'].includes(normName(requested)) ? members.find(m => m.isPersona) : undefined);
        if (!match) {
            return `Error: no member named "${requested}". Members: ${members.map(m => m.name).join(', ')}.`;
        }
        target = { id: match.id, name: match.name };
    }

    const operations = Array.isArray(args?.operations) ? args.operations : (args?.key ? [args] : []);
    if (!operations.length) {
        return 'Error: no operations were given.';
    }

    pending ??= getCommittedState(genType === 'swipe');
    const results = applyOperations(pending, target.id, operations);
    renderPanel();

    return `State of ${target.name} updated: ${results.join('; ')}.\nCurrent state of ${target.name}:\n${formatEntries(pending[target.id])}`;
}

// ---------------------------------------------------------------------------
// Generation lifecycle
// ---------------------------------------------------------------------------

function onGenerationStarted(type, _options, dryRun) {
    if (dryRun) return;
    generationActive = true;
    // A tool call re-runs Generate; keep the pending edits for that follow-up
    if (expectRecursion) {
        expectRecursion = false;
        return;
    }
    pending = null;
    genType = type;
    currentGenId = newId();
}

function onToolCallsPerformed(invocations) {
    expectRecursion = true;
    if (!Array.isArray(invocations) || !invocations.some(x => x.name === TOOL_NAME)) return;

    // The tool call message was just pushed to the chat
    const last = chat[chat.length - 1];
    if (last?.extra?.tool_invocations && currentGenId) {
        last.extra[GEN_KEY] = currentGenId;
    }
}

async function onMessageReceived(messageId, type) {
    if (type === 'first_message') return;
    const id = Number(messageId);
    const message = chat[id];

    if (!message || message.is_user) {
        return;
    }

    let changed = false;
    if (pending) {
        message.extra ??= {};
        message.extra[EXTRA_KEY] = pending;

        // Link this reply and the tool calls that produced its state, so they are removed together
        const link = newId();
        message.extra[LINK_KEY] = link;
        for (const toolMessage of chat) {
            if (hasStateToolCalls(toolMessage) && toolMessage.extra[GEN_KEY] === currentGenId) {
                toolMessage.extra[LINK_KEY] = link;
            }
        }
        changed = true;
    } else if ((type === 'swipe' || genType === 'swipe') && (message.extra?.[EXTRA_KEY] || message.extra?.[LINK_KEY])) {
        // A new swipe must not inherit the snapshot of the swipe it replaced
        delete message.extra[EXTRA_KEY];
        delete message.extra[LINK_KEY];
        changed = true;
    }

    pending = null;
    expectRecursion = false;
    // Keep currentGenId and genType: when the model writes text and calls a tool in one response,
    // this event fires for the text *before* the tool runs, and the follow-up request must still
    // recognise this generation's tool calls. They are cleared when the next generation starts
    // or once nothing is generating anymore (see scheduleCleanup).

    if (changed) {
        syncMesToSwipe(id);
        await saveChatConditional();
    }
    renderPanel();
    scheduleCleanup();
}

function resetGeneration() {
    pending = null;
    expectRecursion = false;
    currentGenId = null;
    generationActive = false;
    renderPanel();
    scheduleCleanup();
}

/** Runs the tool call cleanup once nothing is generating (deleting mid-stream would shift message ids). */
function scheduleCleanup() {
    clearTimeout(cleanupTimer);
    cleanupTimer = setTimeout(() => {
        if (isGenerating()) {
            scheduleCleanup();
            return;
        }
        // Nothing is generating, so the last generation (and any tool rounds) is over
        currentGenId = null;
        genType = null;
        generationActive = false;
        if (pending) {
            // Tool edits whose reply never arrived (failed or aborted)
            pending = null;
            renderPanel();
        }
        cleanupOrphanedToolCalls();
    }, 300);
}

/**
 * Deletes state tool call messages whose reply is gone (swiped away or deleted),
 * or that never got a reply (the generation failed or was stopped).
 * Messages that also hold other tools' calls are kept.
 */
async function cleanupOrphanedToolCalls() {
    if (cleaning || isGenerating()) return;
    cleaning = true;

    try {
        const liveLinks = new Set(chat.filter(m => !hasStateToolCalls(m) && m?.extra?.[LINK_KEY]).map(m => m.extra[LINK_KEY]));
        const orphans = [];

        chat.forEach((message, index) => {
            if (!hasOnlyStateToolCalls(message) || !message.extra[GEN_KEY]) return;
            const link = message.extra[LINK_KEY];
            const orphaned = link ? !liveLinks.has(link) : message.extra[GEN_KEY] !== currentGenId;
            if (orphaned) orphans.push(index);
        });

        // Delete from the end so earlier indices stay valid
        for (const index of orphans.reverse()) {
            await deleteMessage(index, undefined, false, false);
        }

        if (orphans.length) {
            console.debug(`[CharState] Removed ${orphans.length} orphaned state tool call message(s)`);
            renderPanel();
        }
    } catch (error) {
        console.error('[CharState] Tool call cleanup failed', error);
    } finally {
        cleaning = false;
    }
}

// ---------------------------------------------------------------------------
// State panel
// ---------------------------------------------------------------------------

function ensurePanel() {
    let panel = document.getElementById('csw_panel');
    if (panel) return panel;

    panel = document.createElement('div');
    panel.id = 'csw_panel';
    panel.innerHTML = `
        <div class="csw-bar" title="Show or hide character states">
            <i class="fa-solid fa-clipboard-list"></i>
            <span class="csw-bar-title">Character State</span>
            <span class="csw-bar-summary"></span>
            <i class="fa-solid fa-chevron-up csw-bar-chevron"></i>
        </div>
        <div class="csw-body">
            <div class="csw-tabs"></div>
            <div class="csw-content"></div>
            <div class="csw-footer"></div>
        </div>`;

    const sendForm = document.getElementById('send_form');
    sendForm.parentElement.insertBefore(panel, sendForm);

    panel.querySelector('.csw-bar').addEventListener('click', () => {
        settings().panelOpen = !settings().panelOpen;
        saveSettingsDebounced();
        renderPanel();
    });

    panel.addEventListener('focusout', () => {
        setTimeout(() => {
            if (panelDirty && !panel.contains(document.activeElement)) {
                renderPanel();
            }
        });
    });

    return panel;
}

function renderPanel() {
    const panel = ensurePanel();
    const s = settings();
    const hasChat = Boolean(getCurrentChatId()) && (selected_group || characters[this_chid]);

    panel.hidden = !s.stateEnabled || !hasChat;
    if (panel.hidden) return;

    // Don't rebuild while the user is typing in the panel
    if (panel.contains(document.activeElement) && document.activeElement !== document.body) {
        panelDirty = true;
        return;
    }
    panelDirty = false;

    panel.classList.toggle('csw-open', Boolean(s.panelOpen));

    const members = getMembers();
    const state = getEffectiveState();
    const filled = members.filter(m => (state[m.id] ?? []).some(e => e.key?.trim())).length;
    panel.querySelector('.csw-bar-summary').textContent = `${filled}/${members.length} with state`;

    if (!s.panelOpen) return;

    if (!members.some(m => m.id === activeTab)) {
        activeTab = members.find(m => !m.isPersona)?.id ?? members[0]?.id;
    }

    const tabs = panel.querySelector('.csw-tabs');
    tabs.innerHTML = '';
    for (const member of members) {
        const tab = document.createElement('div');
        tab.className = 'csw-tab' + (member.id === activeTab ? ' csw-active' : '');
        tab.textContent = member.isPersona ? `${member.name} (you)` : member.name;
        if (member.isAdmin) {
            const crown = document.createElement('i');
            crown.className = 'fa-solid fa-crown csw-crown';
            crown.title = 'State admin';
            tab.prepend(crown);
        }
        tab.addEventListener('click', () => {
            activeTab = member.id;
            renderPanel();
        });
        tabs.append(tab);
    }

    renderTabContent(panel, members.find(m => m.id === activeTab), state);
}

function renderTabContent(panel, member, state) {
    const content = panel.querySelector('.csw-content');
    const footer = panel.querySelector('.csw-footer');
    content.innerHTML = '';
    if (!member) return;

    const list = state[member.id] ?? [];

    if (!list.length) {
        const empty = document.createElement('div');
        empty.className = 'csw-empty';
        empty.textContent = 'No fields yet.';
        content.append(empty);
    }

    list.forEach((entry, index) => {
        const row = document.createElement('div');
        row.className = 'csw-row';

        const keyInput = document.createElement('input');
        keyInput.className = 'text_pole csw-key';
        keyInput.placeholder = 'field';
        keyInput.value = entry.key;
        keyInput.addEventListener('change', () => editEntry(member.id, index, { key: keyInput.value }));

        const valueInput = document.createElement('textarea');
        valueInput.className = 'text_pole csw-value';
        valueInput.placeholder = 'value';
        valueInput.rows = 1;
        valueInput.value = entry.value;
        valueInput.addEventListener('input', () => autoGrow(valueInput));
        valueInput.addEventListener('change', () => editEntry(member.id, index, { value: valueInput.value }));

        const remove = document.createElement('div');
        remove.className = 'menu_button fa-solid fa-trash-can csw-del';
        remove.title = 'Delete field';
        remove.addEventListener('click', () => editEntry(member.id, index, null));

        row.append(keyInput, valueInput, remove);
        content.append(row);
        requestAnimationFrame(() => autoGrow(valueInput));
    });

    const add = document.createElement('div');
    add.className = 'menu_button csw-add';
    add.innerHTML = '<i class="fa-solid fa-plus"></i> Add field';
    add.addEventListener('click', async () => {
        if (!await guardEdit()) return;
        await commitManualEdit(member.id, l => l.push({ key: '', value: '' }));
        renderPanel();
        const keys = panel.querySelectorAll('.csw-key');
        keys[keys.length - 1]?.focus();
    });
    content.append(add);

    const snapshotIndex = findSnapshotIndex();
    footer.textContent = pending
        ? 'Includes unsaved changes from the reply being generated.'
        : snapshotIndex >= 0
            ? `Saved on message #${snapshotIndex}. Swiping or deleting it rolls this state back.`
            : 'Chat baseline (no message has changed the state yet).';
}

function autoGrow(textarea) {
    textarea.style.height = 'auto';
    textarea.style.height = `${textarea.scrollHeight}px`;
}

async function guardEdit() {
    if (isGenerating()) {
        toastr.info('Wait for the current reply to finish before editing states.');
        return false;
    }
    return true;
}

/**
 * @param {string} memberId
 * @param {number} index
 * @param {{key?: string, value?: string}|null} change Null deletes the entry
 */
async function editEntry(memberId, index, change) {
    if (!await guardEdit()) {
        renderPanel();
        return;
    }
    await commitManualEdit(memberId, list => {
        if (!list[index]) return;
        if (change === null) {
            list.splice(index, 1);
        } else {
            Object.assign(list[index], change);
        }
    });
    if (change === null) {
        renderPanel();
    }
}

// ---------------------------------------------------------------------------
// Admin checkbox in the group member list
// ---------------------------------------------------------------------------

function decorateGroupMembers() {
    const group = openGroupId ? groups.find(g => g.id === openGroupId) : null;

    document.querySelectorAll('.rm_group_members .group_member').forEach(row => {
        const avatar = characters[Number(row.getAttribute('data-chid'))]?.avatar;
        decorateNameOverride(row, group, avatar);

        let toggle = row.querySelector('.csw-admin');

        if (!settings().stateEnabled || !group) {
            toggle?.remove();
            return;
        }

        if (!avatar) return;

        if (!toggle) {
            toggle = document.createElement('label');
            toggle.className = 'csw-admin';
            toggle.title = 'State admin: can read and edit every member\'s state';
            toggle.innerHTML = '<input type="checkbox"><i class="fa-solid fa-crown"></i>';
            toggle.addEventListener('click', e => e.stopPropagation());
            toggle.querySelector('input').addEventListener('change', async (e) => {
                const currentGroup = groups.find(g => g.id === openGroupId);
                if (!currentGroup) return;
                const admins = new Set(currentGroup[GROUP_ADMIN_KEY] ?? []);
                if (/** @type {HTMLInputElement} */ (e.target).checked) {
                    admins.add(avatar);
                } else {
                    admins.delete(avatar);
                }
                currentGroup[GROUP_ADMIN_KEY] = [...admins];
                await editGroup(currentGroup.id, true, false);
                renderPanel();
            });
            row.querySelector('.group_member_icon')?.prepend(toggle);
        }

        toggle.querySelector('input').checked = Array.isArray(group[GROUP_ADMIN_KEY]) && group[GROUP_ADMIN_KEY].includes(avatar);
    });
}

/**
 * Adds a small field to a group member row for the name used in this group instead of the card name.
 * @param {HTMLElement} row
 * @param {object|null} group
 * @param {string|undefined} avatar
 */
function decorateNameOverride(row, group, avatar) {
    let input = /** @type {HTMLInputElement|null} */ (row.querySelector('.csw-name-override'));

    if (!group || !avatar) {
        input?.remove();
        return;
    }

    if (!input) {
        input = document.createElement('input');
        input.type = 'text';
        input.className = 'text_pole csw-name-override';
        input.title = 'Name used for this character in this group, instead of the card name';
        input.placeholder = 'Name in this group';
        // Keep clicks and keys from reaching the member row's own handlers
        for (const event of ['click', 'mousedown', 'keydown', 'keyup']) {
            input.addEventListener(event, e => e.stopPropagation());
        }
        input.addEventListener('change', async () => {
            const currentGroup = groups.find(g => g.id === openGroupId);
            if (!currentGroup) return;
            const overrides = { ...(currentGroup[GROUP_NAME_KEY] ?? {}) };
            const value = input.value.trim();
            if (value) {
                overrides[avatar] = value;
            } else {
                delete overrides[avatar];
            }
            currentGroup[GROUP_NAME_KEY] = overrides;
            await editGroup(currentGroup.id, true, false);
            renderPanel();
        });
        row.querySelector('.group_member_name')?.append(input);
    }

    if (document.activeElement !== input) {
        input.value = getNameOverride(avatar, group);
    }
}

function observeGroupMembers() {
    const container = document.getElementById('rm_group_members');
    if (!container) return;
    new MutationObserver(() => decorateGroupMembers()).observe(container, { childList: true });
}

// ---------------------------------------------------------------------------
// Settings UI
// ---------------------------------------------------------------------------

function addSettingsUi() {
    const s = settings();
    const html = `
    <div class="csw-settings">
        <div class="inline-drawer">
            <div class="inline-drawer-toggle inline-drawer-header">
                <b>Character State &amp; Whispers</b>
                <div class="inline-drawer-icon fa-solid fa-circle-chevron-down down"></div>
            </div>
            <div class="inline-drawer-content">
                <label class="checkbox_label"><input type="checkbox" id="csw_state_enabled"> Enable character state (panel, prompt, tool)</label>
                <label class="checkbox_label"><input type="checkbox" id="csw_whisper_enabled"> Enable whispers (&lt;only_Name&gt; / &lt;hide_Name&gt;)</label>
                <label class="checkbox_label"><input type="checkbox" id="csw_whisper_explain"> Explain whisper syntax to the model (group chats)</label>
                <label class="checkbox_label"><input type="checkbox" id="csw_whisper_hide_user"> Hide whispers not meant for me (shown as <i>wshpsh</i>; edit the message to read them)</label>
                <hr>
                <label for="csw_state_header">State header</label>
                <input type="text" class="text_pole" id="csw_state_header">
                <div class="flex-container">
                    <div class="flex1">
                        <label for="csw_state_position">State position</label>
                        <select id="csw_state_position" class="text_pole">
                            <option value="in_chat">In chat @ depth</option>
                            <option value="in_prompt">After main prompt</option>
                            <option value="before_prompt">Before main prompt</option>
                        </select>
                    </div>
                    <div class="flex1">
                        <label for="csw_state_depth">Depth</label>
                        <input type="number" min="0" max="100" class="text_pole" id="csw_state_depth">
                    </div>
                    <div class="flex1">
                        <label for="csw_state_role">Role</label>
                        <select id="csw_state_role" class="text_pole">
                            <option value="0">System</option>
                            <option value="1">User</option>
                            <option value="2">Assistant</option>
                        </select>
                    </div>
                </div>
                <small>The state tool needs "Enable function calling" in your Chat Completion preset.</small>
            </div>
        </div>
    </div>`;

    $('#extensions_settings2').append(html);

    const bindCheckbox = (selector, key) => {
        $(selector).prop('checked', s[key]).on('input', function () {
            s[key] = !!$(this).prop('checked');
            saveSettingsDebounced();
            onSettingsChanged();
        });
    };
    const bindValue = (selector, key, transform = v => v) => {
        $(selector).val(s[key]).on('input change', function () {
            s[key] = transform($(this).val());
            saveSettingsDebounced();
        });
    };

    bindCheckbox('#csw_state_enabled', 'stateEnabled');
    bindCheckbox('#csw_whisper_enabled', 'whisperEnabled');
    bindCheckbox('#csw_whisper_explain', 'whisperExplain');
    bindCheckbox('#csw_whisper_hide_user', 'whisperHideFromUser');
    bindValue('#csw_state_header', 'stateHeader', String);
    bindValue('#csw_state_position', 'statePosition', String);
    bindValue('#csw_state_depth', 'stateDepth', Number);
    bindValue('#csw_state_role', 'stateRole', Number);
}

function onSettingsChanged() {
    if (!settings().stateEnabled && !settings().whisperEnabled) {
        clearPrompts();
    }
    regexWarned = false;
    checkRegexConflict();
    renderPanel();
    decorateGroupMembers();
    if (settings().whisperEnabled) {
        renderAllWhispers();
    }
}

// ---------------------------------------------------------------------------
// Init
// ---------------------------------------------------------------------------

jQuery(() => {
    extension_settings[MODULE] = Object.assign({}, defaultSettings, extension_settings[MODULE] ?? {});

    addSettingsUi();
    registerTool();
    observeGroupMembers();

    // Group name override: the core sets the speaker's card name right before this event
    eventSource.on(event_types.GROUP_MEMBER_DRAFTED, (chId) => {
        const character = characters[chId];
        const override = character && getNameOverride(character.avatar);
        if (override) {
            setCharacterName(override);
        }
    });

    eventSource.on(event_types.GENERATION_STARTED, onGenerationStarted);
    eventSource.on(event_types.TOOL_CALLS_PERFORMED, onToolCallsPerformed);
    eventSource.on(event_types.MESSAGE_RECEIVED, onMessageReceived);
    eventSource.on(event_types.GENERATION_STOPPED, resetGeneration);
    eventSource.on(event_types.MESSAGE_SENT, () => { pending = null; expectRecursion = false; });

    eventSource.on(event_types.CHAT_CHANGED, () => {
        pending = null;
        expectRecursion = false;
        currentGenId = null;
        generationActive = false;
        clearPrompts();
        renderPanel();
        decorateGroupMembers();
        checkRegexConflict();
        setTimeout(renderAllWhispers, 100);
        scheduleCleanup();
    });

    eventSource.on(event_types.GENERATION_ENDED, () => {
        generationActive = false;
        renderPanel();
        scheduleCleanup();
    });

    for (const event of [event_types.MESSAGE_DELETED, event_types.MESSAGE_SWIPE_DELETED]) {
        eventSource.on(event, () => {
            renderPanel();
            scheduleCleanup();
        });
    }

    for (const event of [event_types.GROUP_UPDATED, event_types.PERSONA_CHANGED]) {
        eventSource.on(event, () => renderPanel());
    }

    eventSource.on(event_types.MESSAGE_SWIPED, (id) => {
        renderPanel();
        renderWhisperMessage(id);
        scheduleCleanup();
    });
    for (const event of [event_types.CHARACTER_MESSAGE_RENDERED, event_types.USER_MESSAGE_RENDERED, event_types.MESSAGE_UPDATED]) {
        eventSource.on(event, (id) => renderWhisperMessage(id));
    }
    eventSource.on(event_types.MORE_MESSAGES_LOADED, () => renderAllWhispers());

    renderPanel();
});
