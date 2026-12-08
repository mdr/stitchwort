'use strict';
// The glued-numeral rule of the TextMate grammar (docs/proposals/negative-arguments.md):
// a `-` glued to a numeral, with no closing character touching it on the left,
// is part of the number. Only the grammar's regular expressions are exercised,
// with JavaScript's engine (lookbehind works the same as in Oniguruma here).
const test = require('node:test');
const assert = require('node:assert');
const path = require('node:path');
const fs = require('node:fs');
const grammar = require(path.join(__dirname, '..', 'syntaxes', 'stitchwort.tmLanguage.json'));

function numberPatterns(node, out = []) {
  if (node && typeof node === 'object') {
    if (node.name === 'constant.numeric.stitchwort' && node.match) out.push(new RegExp(node.match, 'g'));
    for (const v of Object.values(node)) numberPatterns(v, out);
  }
  return out;
}

/** The texts coloured as numbers; earlier patterns take their span first. */
function numbers(text) {
  const taken = new Array(text.length).fill(false);
  const found = [];
  for (const re of numberPatterns(grammar)) {
    for (const m of text.matchAll(re)) {
      const end = m.index + m[0].length;
      if (taken.slice(m.index, end).some(Boolean)) continue;
      taken.fill(true, m.index, end);
      found.push([m.index, m[0]]);
    }
  }
  return found.sort((a, b) => a[0] - b[0]).map((f) => f[1]);
}

test('glued numeral colouring', () => {
  const cases = [
    ['f -1', ['-1']],
    ['x-1', ['1']],
    ['x - -1', ['-1']],
    ['x*-1', ['-1']],
    ['d :=-1', ['-1']],
    ['-1.5', ['-1.5']],
    ['f(-1)', ['-1']],
    ['xs[0]-1', ['0', '1']],
  ];
  for (const [text, expected] of cases) {
    assert.deepStrictEqual(numbers(text), expected, text);
  }
});

test('after a keyword the grammar cannot see the word, so it does not glue', () => {
  // The playground treats `then-1` as a negative numeral (a keyword is not a
  // closing token); a TextMate lookbehind sees only one character, so here
  // `then-1` colours the `1` and leaves the `-` as an operator.
  assert.deepStrictEqual(numbers('then-1'), ['1']);
});

function keywordPatterns(node, out = []) {
  if (node && typeof node === 'object') {
    const captured = Object.values(node.captures || {})
      .some((c) => c && c.name === 'storage.modifier.stitchwort');
    if ((node.name === 'storage.modifier.stitchwort' || captured) && node.match) {
      out.push(new RegExp(node.match, 'g'));
    }
    for (const v of Object.values(node)) keywordPatterns(v, out);
  }
  return out;
}

/** The texts coloured as keywords; earlier patterns take their span first. */
function keywords(text) {
  const taken = new Array(text.length).fill(false);
  const found = [];
  for (const re of keywordPatterns(grammar)) {
    for (const m of text.matchAll(re)) {
      const end = m.index + m[0].length;
      if (taken.slice(m.index, end).some(Boolean)) continue;
      taken.fill(true, m.index, end);
      found.push([m.index, m[0]]);
    }
  }
  return found.sort((a, b) => a[0] - b[0]).map((f) => f[1]);
}

test('byWalking is a keyword, once, wherever it is', () => {
  assert.deepStrictEqual(keywords('byWalking [a] then t'), ['byWalking', 'then']);
  assert.deepStrictEqual(keywords('byWalking'), ['byWalking']);
  assert.deepStrictEqual(keywords('xbyWalking ['), []);
});

test('byFacts is a keyword, with or without brackets', () => {
  assert.deepStrictEqual(keywords('byFacts [a] then t'), ['byFacts', 'then']);
  assert.deepStrictEqual(keywords('byFacts'), ['byFacts']);
  assert.deepStrictEqual(keywords('xbyFacts'), []);
});

// A generator's `some` is a semantic token from the language server (SW-5101),
// not coloured here: the grammar cannot tell it from a call's `some`.
test('a comprehension\'s for, in and if are keywords; some is left to the server', () => {
  const trimmed = (text) => keywords(text).map((k) => k.trim());
  assert.deepStrictEqual(
    trimmed('[for x in xs, some y in ys, if x < 2 => x]'),
    ['for', 'in', 'in', 'if'],
  );
  assert.deepStrictEqual(trimmed('[for some x in xs => x]'), ['for', 'in']);
  assert.deepStrictEqual(trimmed('f(a, some b)'), []);
});

// SW-6271: after a single `.` a keyword is a field or method name.
test('a keyword after a single dot is a name', () => {
  const trimmed = (text) => keywords(text).map((k) => k.trim());
  assert.deepStrictEqual(trimmed('iso.then other'), []);
  assert.deepStrictEqual(trimmed('Iso.then a b'), []);
  assert.deepStrictEqual(trimmed('.then x'), []);
  assert.deepStrictEqual(trimmed('o.exists p'), []);
  assert.deepStrictEqual(trimmed('if c then x.then y else z'), ['if', 'then', 'else']);
  assert.deepStrictEqual(trimmed('[..if c then xs else ys]'), ['if', 'then', 'else']);
});

// SW-5297: in `def Nap.minutes` the function is `minutes`; `Nap` names a type.
test('a dotted definition name colours its last segment as the function', () => {
  const rule = grammar.repository.definition;
  const re = new RegExp(rule.match);
  const scopes = (text) => {
    const m = re.exec(text);
    return Object.entries(rule.captures).map(([i, c]) => [m[i], c.name]);
  };
  assert.deepStrictEqual(scopes('def Nap.minutes (n: Nap)'), [
    ['def', 'storage.modifier.stitchwort'],
    ['Nap.', 'entity.name.type.stitchwort'],
    ['minutes', 'entity.name.function.stitchwort'],
  ]);
  assert.deepStrictEqual(scopes('theorem Std.List.length_nil: x'), [
    ['theorem', 'storage.modifier.stitchwort'],
    ['Std.List.', 'entity.name.type.stitchwort'],
    ['length_nil', 'entity.name.function.stitchwort'],
  ]);
  assert.deepStrictEqual(scopes('def pick (c: Color)'), [
    ['def', 'storage.modifier.stitchwort'],
    ['', 'entity.name.type.stitchwort'],
    ['pick', 'entity.name.function.stitchwort'],
  ]);
});

// SW-5308: a keyword the lexer has and the grammar lacks is coloured as a name
// by the server (or not at all), so every lexer keyword is checked, and each
// is scoped as a modifier, a quiet colour in the default themes.
test('every keyword of the lexer is a keyword of the grammar', () => {
  const lexer = fs.readFileSync(path.join(__dirname, '..', '..', '..', 'crates', 'syntax', 'src', 'lexer.rs'), 'utf8');
  const table = lexer.slice(lexer.indexOf('keyword_table! {'));
  const words = [...table.slice(0, table.indexOf('\n}')).matchAll(/^\s*"(\w+)" =>/gm)].map((m) => m[1]);
  assert.ok(words.includes('let') && words.length > 30, words.join(' '));
  for (const word of words) {
    assert.deepStrictEqual(keywords(word), [word], word);
  }
});

test('keywords and the hole are storage modifiers, so themes colour them quietly', () => {
  const names = new Set();
  const collect = (node) => {
    if (node && typeof node === 'object') {
      if (typeof node.name === 'string') names.add(node.name);
      Object.values(node).forEach(collect);
    }
  };
  collect(grammar);
  assert.ok(names.has('storage.modifier.stitchwort'));
  assert.ok(names.has('storage.modifier.hole.stitchwort'));
  assert.ok(![...names].some((n) => n.startsWith('keyword.other') || n.startsWith('keyword.control')));
});
