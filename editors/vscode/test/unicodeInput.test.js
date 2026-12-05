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
