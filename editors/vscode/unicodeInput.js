'use strict';
// Typing the logic and set symbols: `\` and a name, as in Lean's and Agda's
// editors (docs/proposals/logic-notation.md, "Typing"). Typing `\sub` offers
// `\subseteq`; accepting it replaces the backslash and the name with `⊆`.
// The table, unicodeSymbols.json, is plain data shared with the playground's
// editor (web/editor/src/editor-entry.js, which bundles this file), so it and
// the replacement below can be tested without VS Code or a browser.

const SYMBOLS = require('./unicodeSymbols.json');

/**
 * The `\name` that ends `before` (the text of a line up to the caret), as
 * `{ start, symbol }` where `start` is the index of its backslash, or null.
 * The name must be in the table and the backslash must not follow a word
 * character or another backslash, so `a\cup` and `\\cup` are left alone.
 */
function nameBefore(before) {
  const m = /(?<![\w\\])\\([a-z]+)$/.exec(before);
  if (!m || !Object.hasOwn(SYMBOLS, m[1])) return null;
  return { start: m.index, symbol: SYMBOLS[m[1]] };
}

/**
 * What typing `key` (a space or a tab) at `caret` in `text` does: the new
 * `{ text, caret }` when it ends a known `\name`, else null. A space keeps
 * the space after the symbol; a tab is consumed (the symbol takes its place).
 */
function expandAt(text, caret, key) {
  if (key !== ' ' && key !== '\t') return null;
  const lineStart = text.lastIndexOf('\n', caret - 1) + 1;
  const hit = nameBefore(text.slice(lineStart, caret));
  if (!hit) return null;
  const from = lineStart + hit.start;
  const insert = key === ' ' ? hit.symbol + ' ' : hit.symbol;
  return { text: text.slice(0, from) + insert + text.slice(caret), caret: from + insert.length };
}

/** The `\name` completions as `{ label, symbol }`. */
function completions() {
  return Object.entries(SYMBOLS).map(([name, symbol]) => ({ label: '\\' + name, symbol }));
}

/** Registers the completions for `.sw` files; `vscode` is passed in for tests. */
function register(vscode) {
  const provider = {
    provideCompletionItems(document, position) {
      const before = document.lineAt(position.line).text.slice(0, position.character);
      const m = /\\[a-z]*$/.exec(before);
      if (!m) return [];
      const range = new vscode.Range(position.line, m.index, position.line, position.character);
      return completions().map(({ label, symbol }) => {
        const item = new vscode.CompletionItem(label, vscode.CompletionItemKind.Text);
        item.insertText = symbol;
        item.detail = symbol;
        item.range = range;
        item.filterText = label;
        return item;
      });
    },
  };
  return vscode.languages.registerCompletionItemProvider({ language: 'stitchwort' }, provider, '\\');
}

module.exports = { SYMBOLS, completions, register, nameBefore, expandAt };
