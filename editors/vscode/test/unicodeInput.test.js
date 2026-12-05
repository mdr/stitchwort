'use strict';
const test = require('node:test');
const assert = require('node:assert');
const u = require('../unicodeInput');

test('the set symbols are typed as \\cup \\cap \\subseteq \\supseteq', () => {
  const by = Object.fromEntries(u.completions().map((c) => [c.label, c.symbol]));
  assert.strictEqual(by['\\cup'], '∪');
  assert.strictEqual(by['\\cap'], '∩');
  assert.strictEqual(by['\\subseteq'], '⊆');
  assert.strictEqual(by['\\supseteq'], '⊇');
  assert.strictEqual(by['\\in'], '∈');
});

test('each name is one symbol, and each symbol has one name', () => {
  const symbols = Object.values(u.SYMBOLS);
  assert.strictEqual(new Set(symbols).size, symbols.length);
});

test('a space after a known \\name types the symbol and keeps the space', () => {
  const r = u.expandAt('x \\cup', 6, ' ');
  assert.deepStrictEqual(r, { text: 'x ∪ ', caret: 4 });
});

test('a tab after a known \\name types the symbol and no tab', () => {
  const r = u.expandAt('∀x, x \\in', 10, '\t');
  assert.deepStrictEqual(r, { text: '∀x, x ∈', caret: 7 });
});

test('the text after the caret stays and the caret sits after the symbol', () => {
  const r = u.expandAt('a \\forall b', 9, ' ');
  assert.deepStrictEqual(r, { text: 'a ∀  b', caret: 4 });
});

test('an unknown name, a bare backslash and other keys are left alone', () => {
  assert.strictEqual(u.expandAt('\\nosuch', 7, ' '), null);
  assert.strictEqual(u.expandAt('\\', 1, '\t'), null);
  assert.strictEqual(u.expandAt('\\cup', 4, 'x'), null);
  assert.strictEqual(u.expandAt('\\cu', 3, ' '), null);
  assert.strictEqual(u.expandAt('\\toString', 9, ' '), null);
});

test('a name in the middle of a word or after a backslash is left alone', () => {
  assert.strictEqual(u.expandAt('a\\cup', 5, ' '), null);
  assert.strictEqual(u.expandAt('\\\\cup', 5, ' '), null);
});

test('only the caret line is read', () => {
  const r = u.expandAt('\\cup\n\\cap', 9, '\t');
  assert.deepStrictEqual(r, { text: '\\cup\n∩', caret: 6 });
  assert.strictEqual(u.expandAt('\\cup\n', 5, ' '), null);
});
