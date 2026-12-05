'use strict';
// Typing the logic and set symbols: `\` and a name, as in Lean's and Agda's
// editors (docs/proposals/logic-notation.md, "Typing"). Typing `\sub` offers
// `\subseteq`; accepting it replaces the backslash and the name with `⊆`.
// The table is plain data so it can be tested without VS Code.

const SYMBOLS = {
  forall: '∀',
  exists: '∃',
  in: '∈',
  notin: '∉',
  to: '→',
  iff: '↔',
  and: '∧',
  or: '∨',
  neg: '¬',
  le: '≤',
  ge: '≥',
  ne: '≠',
  subseteq: '⊆',
  supseteq: '⊇',
  cup: '∪',
  cap: '∩',
};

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

module.exports = { SYMBOLS, completions, register };
