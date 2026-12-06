# Conditional and optional items in list literals (SW-6029)

**Status:** proposal, 4 December 2026. Nothing is built. A paper note: no
code was run, and the Stitchwort examples in new syntax are sketches.
Claims are marked **[measured]** (a grep over the repo, given in §2),
**[read]** (read in the file named), **[verified]** (fetched from the
source in "Sources" today), **[estimated]** or **[unverified]**.

Matt's request: "The Dart language has a really nice set of syntax sugar
for list literals, where you can have conditional elements in the list
literal, or … splat things, or you can have an optional value in the list
that gets auto flattened. I'd love to explore how we might expand
Stitchwort's literals to support something similar and what our options
might be."

## 1. In short

- **The problem.** A list where one item is there only sometimes is
  written today by cutting the literal into pieces joined with `++`, each
  conditional piece wrapped as `(if c then [x] else [])`. There are 87
  such lines **[measured]**, most in the formatter's rules. An `Option`
  that should contribute zero or one item needs a `match` or `.somes`.
- **What Stitchwort already has.** Two of Dart's four features: the
  spread (`[a, ..xs, b]`) and `for` (`[for x in xs, if c => e]`), though
  the `for` must be the only item in its brackets. And the other two can
  be spelled today with a spread: `..(if c then [x] else [])` and
  `..opt.toList`. So this is sugar over what exists, not a new mechanism.
- **The change.** One rule: *an item of a list literal may be guarded.*
  The qualifiers a comprehension already has (`for`, `if`, `let`) may
  stand in front of any item, among other items:

  ```
  -- now (tools/fmt/src/Fmt/Rules.sw:118)
  [HardLine] ++ (if note.blankBefore then [Blank] else []) ++ [Doc.text note.text] ++ laterCloserNotes rest
  -- proposed
  [HardLine, if note.blankBefore => Blank, Doc.text note.text, ..laterCloserNotes rest]
  ```

  and, separately, `..` accepts an `Option` as well as a list, so
  `[a, ..opt, b]` has `opt`'s value or nothing.
- **What it should do.** The 87 lines read as one literal each. The
  meaning is the spread that can be written today (`if c => x` *is*
  `..(if c then [x] else [])`), so the kernel sees nothing new, proofs use
  the lemmas about `++` and `if` they use now, and the item isn't
  computed when the condition is false. Today's comprehension becomes the
  special case "one guarded item, starting with `for`".
- **Not proposed:** Dart's `?x` (in Stitchwort `?` is a hole), an `else`
  on a guarded item (the `if … then … else` expression already does it),
  set and map literal forms (there are none; `.toSet` and `.toMap` follow
  the brackets), and any of this in patterns.

## 2. The problem

### What it looks like today

```
-- tools/fmt/src/Fmt/Rules.sw:118: one conditional item in the middle
[HardLine] ++ (if note.blankBefore then [Blank] else []) ++ [Doc.text note.text] ++ laterCloserNotes rest

-- tools/fmt/src/Fmt/Rules.sw:138: one at the end
[BreakParent, LineStart, ..notesAbove comments.above] ++ (if comments.blankBefore then [Blank] else [])

-- tools/fmt/src/Fmt/Rules.sw:995: two items under one condition
Doc.concat (Doc.joinedWith Line runs ++ (if colonBelow then [Line, colonDoc] else []) ++ [gap, typeDoc])

-- games/rogue/src/Rogue/Generate.sw:35-36: named, then joined later
let swords := if depth < deepest then [itemFrom Sword rooms] else []
let amulets := if depth < deepest then [] else [({ loot = Amulet, position = level.goal }: Item)]

-- aoc/src/Aoc/Year2024/Day24/Day24.sw:223: options, flattened
Faulty fixes [Z 0, ..[outputOf gates Xor (X 0) (Y 0), outputOf gates And (X 0) (Y 0)].somes]

-- aoc/src/Aoc/Year2024/Day16/Day16.sw:55: an option and a condition together
| Some next => if maze.isOpen next then [{ reindeer | position = next }] else []
```

The first three are Dart's motivating case exactly: the list's shape
(header, maybe a blank, the text, the rest) is hidden behind brackets and
`++`, and the reader has to put the pieces back together.

### How often

By grep over `aoc/src`, `games`, `tools` and `crates/elab/src/std`,
comment lines left out **[measured]**. "Program files" are those whose
path has none of `Proofs`, `Proof`, `Lemmas`, `Facts`, `Spec` (rough).

| Shape | Lines | aoc | games | tools | std |
|---|---|---|---|---|---|
| `if c then [..] else []` or `then [] else [..]` | 87 (36 in program files, 51 in proofs and specs) | 5 | 3 | 72 | 7 |
| `++ (if …` (includes a few `Text` joins) | 38 | 4 | 0 | 31 | 3 |
| `..(if …`, the spread form | 5 | 1 | 0 | 3 | 1 |
| `.somes` (flatten a list of options) | 5 uses, plus std's own | 5 | 0 | 0 | — |
| `Option.toList` | 0 outside std | 0 | 0 | 0 | 3 |
| `\| None => []` (an upper bound: most end a recursion) | 65 | 11 | 0 | 47 | 7 |
| `filterMap id` | 0 (it is `.somes`) | | | | |

Reading the numbers:

- **Conditional items are common and concentrated.** 72 of the 87 are in
  `tools/fmt`, where a document is a list of pieces and pieces come and
  go with flags. That is the same kind of code as Flutter's widget lists.
  51 of the 87 are in proofs, restating the program's lists.
- **Optional items are rare.** `Option.toList` exists in std and is never
  used outside it; `.somes` is used five times. In a language without
  `null`, a value that may be missing is usually handled where it is
  made. The case for an optional-item syntax rests on taste and on
  future code more than on today's repo.
- **Nobody writes the spread form** (5 lines) though it works, because
  `..(if c then [x] else [])` is no shorter than the `++` form.

## 3. Dart in detail

Sources: the language tour's collections page, and the three feature
specifications (control-flow collections and unified collections, Dart
2.3; null-aware elements, Dart 3.8). All **[verified]** today unless
marked.

**The model.** A collection literal holds *elements*, not expressions.
"During runtime, each element is evaluated, producing zero or more values
that are then inserted into the resulting collection." The grammar is
`element : expressionElement | mapEntry | spreadElement | ifElement |
forElement`, and the bodies of `if` and `for` are elements again, so they
nest "arbitrarily deep".

| Element | Syntax | Meaning |
|---|---|---|
| expression | `e` | one value |
| spread | `...e` | every value of the iterable `e` |
| null-aware spread | `...?e` | the same, or nothing if `e` is `null` |
| `if` | `if (c) element`, with optional `else element`, and `else if` chains; also `if (e case pattern) element` | the chosen branch's values; nothing if false and no `else` |
| `for` | `for (var x in xs) element`, and the C-style `for (init; cond; step) element` | the body's values, once per turn |
| null-aware element (3.8) | `?e` | `e`'s value unless it is `null` |
| null-aware map entry (3.8) | `?k: v`, `k: ?v`, `?k: ?v` | the entry unless the marked part is `null` |

```dart
var items = [0, if (includeItem) 1, 2, 3];
var items = [0, if (name == 'orange') 1 else 10, 2, 3];
var items = [1, for (var n in numbers) n * n, 7];
var items = [0, ...?a, ...?b, 4];
var items = [1, ?absentValue, ?presentValue, absentValue, 5]; // [1, 3, null, 5]
```

**Several values under one condition** take a spread of a nested
literal, which the tour calls "common and idiomatic":
`if (condition) ...[multiple(), things()]`.

**Order and effects.** Elements are added in source order. An `if`
evaluates its condition, then only the chosen branch. In `?k: v` the key
is evaluated first and, if it is `null`, the value is never evaluated; in
`k: ?v` both are evaluated and the entry dropped afterwards.

**Typing.** An `if` without `else` has its body's type; with `else`, the
least upper bound of the two. The literal's expected element type flows
down into the bodies. A condition can promote a variable inside its
branch. `?e` is inferred against the nullable element type and
contributes the non-null type.

**Sets and maps.** The same elements work in `{…}` set and map literals.
Dart has to work out which a `{…}` is: when a literal holds only spreads,
`if`s and `for`s, "the disambiguation will happen during type inference",
and one it can't decide (`{...dyn}`) is an error. A repeated set element
is dropped ("the first one wins"); a repeated map key takes the later
value. In `const` literals `if` and spread are allowed and `for` is not.

**Parsing `?e`.** `?` already means four other things in Dart. The
specification argues there is no clash because "the preceding token will
usually be `,`, `[`, `{`, or `:`", none of which can come before the
other uses. `?e` takes an expression, not an element, so it doesn't nest.

**Why Dart added it.** Flutter builds a screen as nested constructor
calls with lists of children; the aim is that "the textual layout of the
code reflects the nesting structure of the resulting user interface". A
child that is sometimes absent forced the list out into statements
(`var children = [...]; if (c) children.add(...)`), and "the code has
lost its top-down structure". Filtering out `null`s afterwards, or a
spread of a `?:`, worked but "still doesn't make the *intent* of the code
clear". For `?e` the argument was consistency: it "seems strange to have
null-aware spreads, but not null-aware single values".

**Criticisms.** The control-flow specification lists its own: users may
find an `if` inside a literal confusing; it is a "garden path" that
raises expectations it doesn't meet (`while`, statement blocks in a
body); and spread is "not a natural or obvious" way to put several items
in one body. It left out `while` on purpose: a body that only yields a
value has "no room" for the side effect that would end the loop. I
searched for criticism from outside the Dart team and found style advice
(keep them to one line; the Flutter style guide) but no argued critique
**[searched; none found]**.

## 4. Other languages

| Language | Conditional item | Optional item | Spread | Loop in a literal | Mechanism |
|---|---|---|---|---|---|
| **Dart** | `if (c) x`, `else` | `?x` (3.8) | `...xs`, `...?xs` | `for (x in xs) e` | elements, in list, set and map literals **[verified]** |
| **JavaScript** | `...(c ? [x] : [])`; MDN gives this as the idiom, since `c ? x : undefined` leaves an `undefined` in the array | none in arrays; in objects `...(c && {k: v})` works because spreading a falsy value adds nothing | `...xs` | none | spread only **[verified]** |
| **Python** | `*([x] if c else [])` | none | `*xs` in list, set and tuple displays, `**d` in dicts (PEP 448) | comprehensions, as the whole display; `[*x for x in xs]` was left out of PEP 448 over "strong concerns about readability" | spread plus comprehensions **[verified]** |
| **Kotlin** | `buildList { add(a); if (c) add(x) }` | `listOfNotNull(a, b)` drops `null`s | `addAll(xs)` inside `buildList`; `*array` in varargs | `for` inside `buildList` | a builder lambda with a mutable list as receiver, ordinary statements inside **[verified]** |
| **Swift** | `if c { x }` inside a result builder | through `buildOptional` **[unverified: the reference page didn't load]** | no | `for` through `buildArray` | result builders: the compiler rewrites statements into calls of the builder's methods (`buildEither`, `buildArray`); per builder type, not for array literals **[verified for `if`-`else` and `for`]** |
| **Scala** | `xs ++ Option.when(c)(x)` | `xs ++ opt`: an `Option` converts to an `Iterable` implicitly (`option2Iterable`) | `++`; `xs*` in varargs | `for … yield` | library, plus the implicit conversion; `when`'s value is by-name, so it isn't computed when `c` is false **[verified]** |
| **Haskell** | `[x \| c]`, a comprehension with no generator, joined with `++` | `maybeToList m`, `catMaybes` | `++` | comprehensions; with `MonadComprehensions` a guard is `guard c` in any `Alternative` | comprehension as a one-item list **[verified for the guard rule; the `[x \| c]` idiom from memory]** |
| **Nix** | `++ lib.optional c x` (`Bool -> a -> [a]`), `lib.optionals c xs` | none | `++` | none | library; lazy, so `x` isn't computed when `c` is false **[`optional` verified; `optionals` unverified today]** |
| **Gleam** | none | none | `[a, ..xs]`, at the front only | none | **[verified: the tour shows only prepending]** |
| **Elm, Lean 4, Idris 2** | none in literals; `List.filterMap identity`, `++ if c then [x] else []` | — | `++` | Lean and Idris: see comprehensions.md §2 | **[unverified, from memory]** |

Four families come out of this:

1. **Elements** (Dart): the literal's grammar grows. Shortest to read;
   costs syntax.
2. **Spread only** (JavaScript, Python): one mechanism, and the
   conditional is spelled as a spread of a small list. This is where
   Stitchwort is today.
3. **Builders** (Kotlin, Swift): leave the literal; write statements that
   add items. General (any control flow) but no longer a literal, and in
   Swift a large compiler feature.
4. **Library** (Nix, Scala, Haskell): `optional c x`. Needs laziness or
   by-name arguments to avoid computing `x`, which Stitchwort doesn't
   have: a `List.when c x` would run `x`'s abilities before looking at
   `c`.

Scala's implicit `Option`-to-`Iterable` is the closest precedent for
"an optional value that flattens" in a typed language without `null`.

## 5. Options for Stitchwort

What exists, for reference (`docs/syntax.md`, "List spreads", "List
comprehensions" **[read]**):

- `[a, ..xs, b, ..ys]`: spreads anywhere; a final spread is a `Cons`
  chain, others are `List.append`.
- `[for p in xs, some p in ys, let p := e, if c => result]`: the only
  item in its brackets; must start with a generator; the result may be a
  spread (`=> ..e`).
- `if c then a else b`; I found no `if` without `else` in syntax.md
  **[read, not checked in the parser]**.
- `?` is a hole and an ordinary atom (`crates/syntax/src/parser.rs:4951`,
  `lower/exprs.rs:772` **[read]**).
- No set, map or array literal: `[…].toSet`, `.toMap`, `.toArray`.
- `Option.toList`, `List.somes`, and the `Emit` ability with
  `Emit.items`.

### 5.1 Do nothing new: the spread forms

Everything Dart does can be written now:

| Dart | Stitchwort today |
|---|---|
| `if (c) x` | `..(if c then [x] else [])` |
| `if (c) x else ...ys` | `..(if c then [x] else ys)` |
| `?opt` | `..opt.toList` |
| `...?optList` | `..optList.getOr []` |
| `for (x in xs) f(x)` among other items | `..[for x in xs => f x]`, or `..xs.map f` |

Cost: nothing. But the conditional form is 25 characters of wrapping
around `c` and `x`, which is why the repo doesn't use it (5 lines against
87).

### 5.2 Library functions

`List.when (c: Bool) (x: a): List a`, used as `..List.when c x`, and
perhaps `Bool.then`. Short, but the item is computed whether or not `c`
holds: wasted work, and wrong if computing it uses an ability (a `Fail`
in the item would fail the whole literal). A thunk fixes that and loses
the brevity: `..List.when c (() => x)`. Not recommended as the answer;
harmless as a small std addition.

### 5.3 A builder with `Emit`

```
Emit.items (() =>
  Emit.emit HardLine
  if note.blankBefore then Emit.emit Blank else ()
  Emit.emit (Doc.text note.text)
  Emit.forEach (laterCloserNotes rest))
```

This is Kotlin's `buildList`, and it works today. It handles any control
flow. But it is longer than the `++` form for the common case, it runs
through a handler (the comprehensions note measured `Each` about 2.8×
slower than `flatMap`; `Emit` not measured here **[unverified]**), and a
proof has to go through `Emit.itemsAppend` instead of seeing a list. Right
for producers that are real computations; wrong as the everyday answer.

### 5.4 Guarded items (recommended)

**The rule.** An item of a list literal is one of:

| Item | Meaning | Status |
|---|---|---|
| `e` | one element | exists |
| `..e` | the elements of `e` | exists |
| `qualifiers => item` | the item, for each combination the qualifiers produce | **new as a general item**; today only as the whole literal, starting with `for` |

where the qualifiers are the comprehension's own, separated by commas:
`for p in xs` (and `p in xs`, `some p in xs` after the first), `if c`,
`let p := e`. Two restrictions are lifted and nothing else changes:

1. A guarded item may sit among other items: `[a, for x in xs => f x, b]`.
2. Its qualifiers may start with `if` (or `let`), with no generator:
   `[a, if c => x, b]`.

Today's comprehension is then the case of one guarded item starting with
`for`, and "a spread as the result" (comprehensions.md §4.7) stops being
a special rule: the result is an item, and `..e` is an item.

Dart's features, in this system:

| Dart | Guarded items |
|---|---|
| `if (c) x` | `if c => x` |
| `if (c) ...[x, y]` | `if c => ..[x, y]` |
| `if (c) x else y` | `if c then x else y` (the expression, unchanged) |
| `if (c) x else ...ys` | `..(if c then [x] else ys)` |
| `for (x in xs) f(x)` | `for x in xs => f x` |
| `for (x in xs) if (p(x)) x` | `for x in xs, if p x => x` |
| `if (e case Some(x)) x` | `..e` (§5.5) or `some Some x in [e] => x` (not worth writing) |

**Lowering.** A guarded item is a spread of what it produces, and an
`if` with no generator is an `if` expression over lists:

| Written | Becomes | Same term as |
|---|---|---|
| `[a, if c => x, b]` | `Cons a (List.append (if c then [x] else []) [b])` | `[a, ..(if c then [x] else []), b]` |
| `[a, if c => x]` (last) | `Cons a (if c then [x] else [])` | `[a, ..(if c then [x] else [])]` |
| `[a, if c => ..xs, b]` | `Cons a (List.append (if c then xs else []) [b])` | `[a, ..(if c then xs else []), b]` |
| `[a, for x in xs => f x, b]` | `Cons a (List.append (List.map xs f) [b])` | `[a, ..xs.map f, b]` |
| `[for x in xs, if c => e]` (alone) | as today | as today |

So every new form has a hand-written spelling with the same hash, and
existing comprehensions keep theirs. The repo's present `++` spellings
(`[a] ++ (if c then [x] else []) ++ [b]`) are equal lists but not the same
term; they should be convertible by computing the `++` of the literal
pieces **[estimated, not run]**, so a proof about a rewritten function
mostly survives, but hashes move.

**Typing.** The item is checked against the literal's element type, as a
plain item is; `c` against `Bool`. With `if h: c => x` the item has the
proof `h`, as a comprehension guard does today.

**Order and abilities.** Left to right, as spreads are now. The condition
runs where the item stands; the item runs only if it holds. This falls
out of the lowering: it is the `if`.

**No `else`.** With one item on each side, `if c then x else y` is
already an expression and an item. The cases that need more (a spread on
one side) are rare and have the `..(if …)` form. Leaving `else` off the
guarded item keeps one meaning for `=>` in brackets and avoids a second
way to write an `if`. It can be added later without breaking anything.

**The alternative spelling: `if c then x`.** An `if` with no `else`,
allowed only as a list item:

```
[HardLine, if note.blankBefore then Blank, Doc.text note.text, ..laterCloserNotes rest]
```

It reads as English and is closest to Dart, and `else` comes for free
(`if c then x else ..ys`, branches being items). Against it: the same
thing would then be spelled two ways inside brackets (`[for x in xs, if c
=> x]` but `[if c then x]`); `if c then x, y` puts a missing `else` one
comma away from a different program; and an `if` without `else` exists
nowhere else in the language. This is D3957.

### 5.5 Optional items

| | Spelling | Notes |
|---|---|---|
| **O1** | `..opt.toList` | works today; 8 characters of ceremony; never used in the repo |
| **O2** | `..opt` | **recommended.** `..` takes a `List`, a `NonEmptyList` or an `Option`; the compiler reads an `Option` through `Option.toList`, as a comprehension reads a `NonEmptyList` source through `toList` today. Same term and hash as O1 |
| **O3** | `?opt` | Dart's. `?` is a hole, and an atom, so `[?x]` today most likely reads as the hole applied to `x` **[read; not run]**. Giving `?` a second meaning by position is how Dart ended up with five; a hole is something people type mid-edit, exactly in places like this. Rejected |
| **O4** | `some opt`, `opt?`, `x <- opt` | each looks like something else (`Some`, a postfix operator nothing has, `let p <- e`). Rejected |
| **O5** | `for x in opt => x` | an `Option` as a comprehension source. Longer than O1. Not proposed |

O2 says "splice in whatever is in here", which is what an `Option` is: a
container of none or one. The cost is that `..e` no longer tells the
reader "many"; the type does. Where the spread's type isn't known when it
is checked, it is taken to be a `List`, as for comprehension sources.

An optional *list* (Dart's `...?xs`) stays `..xs.getOr []`. With no
`null`, an `Option (List a)` is unusual, and `..opt` on one is ambiguous
between "the list as one element" and "its elements".

### 5.6 What is not proposed

- **Patterns.** `[a, if c => x, b]` as a pattern would have to match
  lists of two lengths, and `[a, ..opt, b]` the same. A list pattern is a
  constructor form (`Cons` chains ending in `[]` or a rest), which is why
  `..` in patterns is last-only (list-spread.md §2). Varying lengths are
  what several arms or an or-pattern are for.
- **Set, map and array literals.** There are none to extend: the
  brackets build a list and `.toSet`, `.toMap` or `.toArray` follows. So
  everything here reaches them free:
  `[("a", 1), if verbose => ("level", 2), ..extra].toMap`. Dart's
  `k: ?v` is `..v.map (value => (k, value))` with O2. Dart's set-or-map
  inference problem doesn't arise.
- **`while`, statements in bodies:** Dart's "garden path". The answer
  stays `Emit` (§5.3) or a helper function spread in.

## 6. Consequences

**Parser.** At the start of an item, `for`, `if` and `let` are keywords
(`crates/syntax/src/lexer.rs` keyword table **[read]**).

- `for`: starts a guarded item; no clash (it starts nothing else).
- `if`: read the condition, which already stops at `then` or `=>` (a
  guard's rule: syntax.md "Guards"); `then` makes it the expression,
  `=>` a guarded item. One token decides, after the condition. A lambda
  in the condition needs brackets, as in a `match` guard.
- `let`: `let x := e; body` is an expression `let` today (syntax.md line
  50 **[read]**); as a first qualifier it would be `let x := e, … =>`.
  The `;` against the `,` decides, but late. Simplest: a guarded item
  starts with `for` or `if` only; `let` stays a later qualifier.
- **Commas.** Before `=>`, a comma separates qualifiers; after the
  result, items. `[if c => x, y]` has `y` always. This is Dart's rule and
  the one real reading hazard: a writer who wants both under `c` must
  write `if c => ..[x, y]`. A lint can catch the suspicious layout
  (`if c => x, y` on one line with `y` indented under `x` is not
  detectable; a formatter that puts each item of a literal with a guarded
  item on its own line makes it visible).
- `[for x in xs, y in ys => e]` is unchanged: after `for`, everything up
  to `=>` is qualifiers.
- The parse error for a comprehension starting with `if` goes away;
  `=> ..e, x` (an error today) becomes two items, which changes no
  program that checks now.

**Kernel, hashes.** Nothing new reaches the kernel: `Cons`,
`List.append`, `if`, and the three list functions. No existing program's
hash changes. Code rewritten from the `++` spellings gets new hashes
(§5.4).

**Goals and messages.** Inside brackets an `append` already prints as the
items and spreads it was built from (syntax.md, "List spreads"), so a
goal shows `[a, ..(if c then [x] else []), b]`. Following D3796 (show the
calls, for comprehensions), I'd leave that as it is: it is readable, and
it is the form `cases` on `c` acts on. Printing it back as `if c => x`
is a later option, by the rule ranges follow.

**Proofs.** What a proof sees is an `if` inside an `append`:

- After a case split on `c`, each branch is a literal with plain items
  and spreads, and computes as today.
- Membership: `List.memAppend` and the `Cons` facts apply as now. A
  small lemma would save the split: `y ∈ (if c then [x] else []) ↔ c ∧ y
  = x`, and for O2 `y ∈ opt.toList ↔ opt = Some y`.
- Length: `List.lengthAppend` gives `1 + (if c then [x] else []).length +
  …`; a lemma `(if c then [x] else []).length = if c then 1 else 0`
  (or `Bool.toNat c`) puts it in a form `arithmetic` can use after the
  split **[estimated: how `arithmetic` treats an `if` not checked]**.
- A guarded item in the middle is a stuck `append` until `c` is known,
  the cost list-spread.md §2 recorded for middle spreads. It is the same
  cost the `++` spelling has now.

**`NonEmptyList`.** Where a `NonEmptyList` is expected, "the first item
that isn't a spread is the head" (syntax.md **[read]**). A guarded item
counts as a spread there, since it may produce nothing: `[a, if c => x]`
is a `NonEmptyList` with head `a`; `[if c => x]` alone is the error a
spread-only literal gets today, with a note that a guarded item may be
empty. Same for `..opt`.

**Formatters.** Both must agree (Matt, 20 Nov 2026).

- *Rust formatter:* a guarded item prints as `quals => item`. A literal
  that fits stays on one line; one that breaks puts each item on its own
  line, as now. Today's comprehension layout is kept when the guarded
  item is alone. New syntax, so allowed under the freeze (D3677).
- *`tools/fmt`:* spreads are inside its proved slices
  (`tools/fmt/src/Syntax/FollowsBase.sw`, `followsListSpread`
  **[read]**). The new items start outside every slice, so it refuses a
  file that has one, as the rule for new syntax says; that accepts no
  less than today. But `tools/fmt` is where 72 of the 87 lines are, and
  it formats itself, so it can't use the syntax until a slice reads it.
  Moving it into a slice is scope, Matt's (D3688, D3704): D3959.
  `..opt` needs nothing from either formatter: it is a spread.

**LSP and lints.** Hover on a guarded `if` shows the spread it means.
A new hint (`conditional-item`) finds `..(if c then [x] else [])`
(same term, so `lint --fix` may apply it) and `(if c then [x] else [])`
as an operand of `++` between literals (not the same term: a suggestion
only, and never inside a proved tool without rechecking). The
`comprehension` lint is unchanged.

**Docs.** `docs/syntax.md`: "List comprehensions" becomes a part of a
"List items" section, and the crib gets a line. `docs/guide/03-data.md`
gets a short checked example. The feature tour: not a new page (the tour
is highlights); one more example on `46-comprehensions.sw` showing a
conditional item, which is the striking part.

**Size [estimated, in agent time, from the comprehension and spread
lanes]:** stage 1 about an hour of Opus (parser, lowering, Rust
formatter, errors, docs); `..opt` about 30 minutes; the `tools/fmt`
slice work is the large item and can't be estimated before its sketch.

## 7. Recommendation

Adopt Dart's idea, in Stitchwort's existing words. Dart's "elements" are
what a comprehension's result already is; the proposal lets that form be
an item like any other, instead of adding a second conditional syntax
beside it.

| Stage | What | Depends on |
|---|---|---|
| 1 | `if c => item` as a list item, anywhere in a literal; lowering to the spread; Rust formatter, errors, hover, syntax.md, guide; `tools/fmt` refuses it | D3956, D3957 |
| 2 | `..opt` for an `Option`; lemmas `memIfSingleton`, `lengthIfSingleton`, `Option.memToList` (names to be settled) | D3958 |
| 3 | `for … => item` among other items (the same parser path as stage 1; small) | stage 1 |
| 4 | The `conditional-item` lint; rewrite the `aoc`, `games` and std sites (15 lines). As built (SW-6166): the lint fires on `..(if c then [x] else [])` and `xs ++ (if c then [x] else [])`, the shapes whose fix is the same term; a conditional on the left of `++` elaborates as another term, so the repo's other sites (those, `then [] else [x]`, `let` bindings joined later) stay as written, and no `aoc`, `games` or std site fired | stage 1 |
| 5 | `tools/fmt`: read and print guarded items inside a slice, proofs extended, then rewrite its 72 lines | D3959 |

Stage 1 is the whole of the visible benefit for conditional items. Stage
5 is where most of the lines are and most of the cost.

Calls I made (reversible; say if you disagree): no `else` on a guarded
item; a guarded item starts with `for` or `if`, not `let`; goals print
the spread form; no optional-list spread; nothing in patterns; no
`List.when`.

## 8. Questions for Matt

**D3956: Let a list literal have conditional items, as sugar for a
spread of an `if`?** [rec: yes]
*Problem:* a list with a sometimes-present item is cut into pieces joined
by `++`, with `(if c then [x] else [])` around the piece: 87 lines, 72 of
them in the formatter's rules **[measured]**. *Change:* an item may be
guarded, `[a, if c => x, b]`, meaning exactly `[a, ..(if c then [x] else
[]), b]`. *Effect:* those lists read as one literal in the order of their
items; the item isn't computed when `c` is false; the kernel, hashes of
existing code and the lemmas proofs use are unchanged.

**D3957: Which spelling for the conditional item?** [rec: `if c => x`]
*Problem:* user-visible language. *Options:* `if c => x`, the guard a
comprehension already has, so brackets have one conditional form and
today's comprehension is a special case of it; or `if c then x`, an `if`
without `else` allowed only as an item, which reads as English, is
closest to Dart, and gets `else` free. *Effect:* the first keeps one
system (and `else` is the existing `if … then … else` expression); the
second reads better alone but gives brackets two spellings of a
condition and makes a missing `else` a silent change of meaning.

**D3958: Optional items: let `..` take an `Option`?** [rec: yes, `[a,
..opt, b]`; not Dart's `?opt`]
*Problem:* an `Option` that should add its value or nothing needs
`..opt.toList` (never used in the repo) or a `match`. Dart's `?x` can't
be used: `?` is a hole. *Change:* `..` reads an `Option` through
`Option.toList`, as comprehension sources read a `NonEmptyList`.
*Effect:* Dart's "optional value that flattens", with no new token; the
price is that `..e` no longer always means "many". Demand in today's
code is small (5 `.somes`, 0 `Option.toList` **[measured]**), so the
alternative is to add nothing and write `.toList`.

**D3959: Should `tools/fmt` read conditional items inside a proved
slice?** [rec: yes, as its own lane after stage 1, starting with a
sketch]
*Problem:* 72 of the 87 lines are in `tools/fmt`, which formats itself
and refuses syntax outside its slices; until a slice reads the new item,
the code that wants it most can't use it. *Change:* extend a slice's
grammar and proofs to guarded items (scope: D3688, D3704). *Effect:* the
formatter's rules read as lists of pieces; the cost is proof work that
needs a sketch before it can be sized, and rechecking the proofs about
the rewritten rules, whose terms change.

## Sources

Fetched 4 December 2026.

- Dart, "Collections" (elements, examples):
  https://dart.dev/language/collections
- Dart, control-flow collections specification (motivation, typing, no
  `while`, drawbacks):
  https://github.com/dart-lang/language/blob/main/accepted/2.3/control-flow-collections/feature-specification.md
- Dart, unified collections specification (grammar, set or map, spreads,
  duplicates, `const`):
  https://github.com/dart-lang/language/blob/main/accepted/2.3/unified-collections/feature-specification.md
- Dart, null-aware elements specification (3.8):
  https://github.com/dart-lang/language/blob/main/accepted/3.8/null-aware-elements/feature-specification.md
- Python, PEP 448: https://peps.python.org/pep-0448/
- JavaScript, MDN "Spread syntax":
  https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Operators/Spread_syntax
- Kotlin, `buildList`:
  https://kotlinlang.org/api/core/kotlin-stdlib/kotlin.collections/build-list.html
  and `listOfNotNull`:
  https://kotlinlang.org/api/core/kotlin-stdlib/kotlin.collections/list-of-not-null.html
- Swift, "Result Builders" in *The Swift Programming Language*:
  https://github.com/swiftlang/swift-book/blob/main/TSPL.docc/LanguageGuide/AdvancedOperators.md
- Scala, `Option.when`, `Option.unless`, `option2Iterable`:
  https://www.scala-lang.org/api/current/scala/Option$.html
- GHC, monad comprehensions:
  https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/monad_comprehensions.html
- Nix, `lib.lists.optional`: https://noogle.dev/f/lib/lists/optional
- Gleam language tour: https://tour.gleam.run/everything/
- In the repo: `docs/proposals/list-spread.md`,
  `docs/proposals/comprehensions.md`, `docs/proposals/non-empty-lists.md`
  §7, `docs/syntax.md` ("List spreads", "List comprehensions", "Goals,
  `?`").
