# Proposal: should a decimal with no type be a `Rat`?

**Status:** draft 1, 7 December 2026. Ticket SW-6233. An addendum to
[rat-literals.md](rat-literals.md), which it doesn't repeat: read that note's §2 (the
language survey and pitfalls) and §4 first. Written against `main` at `c62206387`, after
SW-6225 (total `Rat` division) and SW-6226 (numerals, decimals and `/` at an expected
`Rat`) merged. A paper note: nothing was built or run. Questions for Matt are D4004 and
D4005 ([§8](#8-questions-for-matt)).

Matt, 7 Dec 2026: "I wonder even if we should flip the defaults and 0.1 literal is a Rat
unless in a Float context". This reopens D4001 (answered: exact where a `Rat` is expected,
`Float` when nothing says).

Labels: **[read]** read in this repository at the place given; **[cited]** read today in
the source linked in [§10](#10-sources); **[inferred]** my reasoning from read or cited
facts; **[estimate]** a rough figure, not measured; **[unverified]** from memory, not used
to support a conclusion.

## 0. Summary

- **The problem.** A decimal that nothing gives a type is a `Float` today, so
  `test "t" := 0.1 + 0.2 == 0.3` fails and `theorem t: 0.1 + 0.2 = 0.3` is false, in a
  language whose point is that what you write can be proved. And it becomes a `Float`
  *at once*, without looking at how it's used: `let h := 0.5` followed by `r + h` with
  `r: Rat` is a type error (`examples/reject/rat-literal-untyped-decimal.sw`), though the
  same code with a whole number works.
- **What I found.** The default decides much less than it sounds. Every function,
  field and export in Stitchwort states its types, so a decimal nearly always has a type
  from its surroundings. In the repository, none of the roughly 100 decimals in program
  code (the trip journal, the playlist, the exports) would change under a flip; AoC, the
  roguelike, `tools/` and `web/` have no decimal literals at all. What the default
  governs is the leftover: expressions made only of literals (tests, theorems,
  playground one-liners, `${0.1 + 0.2}`), about 25 such places in the examples and about
  70 in `Float`'s own tests.
- **The change I recommend (option C).** Two steps.
  1. A decimal waits for its type the way a whole numeral already does, so `let h := 0.5`
     then `r + h` works. This is right whatever the default is, and I treat it as decided
     (it is what rat-literals.md said would happen).
  2. When nothing ever says the type, the decimal is a `Rat`, exactly the number written.
     Any `Float` in sight (an annotation, a parameter, a field, a `Float` operand, a
     `Float` function) still makes it a `Float`, as now. No exception for `1e-3`.
  And, so the flip is pleasant rather than odd, a `Rat` whose decimal form ends prints as
  that decimal: `${0.1 + 0.2}` shows `0.3`, not `3/10` (D4005).
- **What it should do.** `0.1 + 0.2 == 0.3` is true and provable with no annotation;
  every program that mentions `Float` behaves as today; nothing ever falls back from
  exact to approximate (D2543). The cost: Stitchwort differs from every mainstream
  language on what `let x := 0.1` is, `Float`'s own literal-only tests must say
  `Float`, and code with no types anywhere that multiplies decimals in a loop is slow
  where a double would be instant.
- **Confidence.** Step 1: high. Step 2: moderate. The measurement says the flip is
  low-risk and low-reach; the case for it is about the meaning of literal-only
  statements, not about real programs, which are unaffected either way. Option D (step 1
  only, default stays `Float`) is a sound place to stop.

## 1. Where we are

- A decimal checked against an *unknown* type makes it `Float` on the spot:
  `Class::Unknown if cx.unify(&float, expected)?` (`crates/elab/src/numbers.rs:321`), and
  an inferred decimal is a `Float` outright (`infer_decimal`, `numbers.rs:351`) **[read]**.
- A whole numeral does neither. Checked against an unknown it is queued
  (`queue_number`, `numbers.rs:438`); inferred, it gets a fresh unknown and waits
  (`infer_number`, `crates/elab/src/check.rs:3439`); at the end of the declaration its
  default is `Nat` (`Priority::Nat`, `numbers.rs:482`, `crates/elab/src/queue.rs:229`),
  and a later mismatch explains "this type became `Nat` because of the literal"
  (`explain_default`, `numbers.rs:755`) **[read]**.
- In arithmetic, step 2 of the ladder says a decimal makes the whole expression a
  `Float`, unless an operand with no literal in it is a `Rat` (`numbers.rs:1350-1359`).
  To find that out, SW-6226 added a speculative pass that infers each operand and undoes
  it (`rat_leaf_decides`, `numbers.rs:2076`) **[read]**.
- A decimal literal makes its file depend on `Std.Float`, whether or not it ends up a
  `Float` (`crates/elab/src/module.rs:4867`) **[read]**.
- `Rat` prints as `3/4`, `-1/2` or `5` (`crates/elab/src/std/Rat/Rat.sw:251`). It had no
  `toFloat`, `toDecimalText`, `floor` or `abs` when this was written; SW-6229 added them
  **[read]**.

So rat-literals.md §4 was wrong in one place: "`let h := 0.5` followed by `r + h` makes
`h` a `Rat`" holds for whole numerals and not for decimals. SW-6226 recorded that as a
reject example rather than fixing it.

## 2. What the repository says

Counted with grep over every `.sw` file in `examples/`, `aoc/`, `games/`, `tools/`,
`web/`, `docs/` and std; nothing was run. 477 lines contain something shaped like a
decimal. The all-literal count for `Float/Theory.sw` is from a script that splits tests
at `∧` and looks for conjuncts with no identifier, so read it as "about".

| Where | Lines | What they are | Under a flip |
|---|---|---|---|
| `aoc/` (772 files) | 3 | all inside text (`Day10/Tests/Examples.sw:48`, a grid row `765.987`) | nothing: no decimal literals |
| `games/rogue` (29 files) | 0 | no decimals, and no mention of `Float` | nothing |
| `web/` (54 `.sw` files) | 0 | | nothing |
| `tools/fmt` | 13 | all inside source text under test (`Fmt/Tests/MustAccept1.sw:144`, `"def n: Float := 1.5\n"`) | nothing |
| Trip journal (`examples/projects/accept/trip-journal`) | 72 | program code and tests on `Float` fields and parameters (`Trip/Model.sw:86`, `Trip/Tests.sw:188`) | **0 change**: every one has a `Float` beside it or expected |
| Other programs on `Float`: `float-playlist.sw`, `param-defaults.sw`, `new-type-*.sw`, `examples/extract/float-*.sw` | 19 | fields, parameter defaults, `new` types over `Float`, exports | 0 change |
| `Float`'s example tests: `float-operations.sw`, `float-literals.sw`, `negative-arguments.sw`, `operators-neg.sw`, `rat-literals.sw` | about 75 | about 50 have a `Float` function or value in the expression; **about 23 are literal-only** | see below |
| `docs/guide/examples/values.sw` | 6 | one literal-only (`:114`) | 1 rewrite |
| std `Float/Float.sw`, `Float/Theory.sw` | 266 | theorems over `Float` variables, and tests; **about 68 literal-only conjuncts** in about 25 tests | each needs `Float` said once |
| reject examples | 12 | | 2 become accepted |

The literal-only places, by what would happen to them:

- **Would become a `Rat` and still pass, now testing something else** (the dangerous
  kind, since nothing goes red): `float-literals.sw:46` (`0.5 + 0.25 = 0.75`), `:47`,
  `:48` (`0.0 + -0.0 = 0.0`), `:25`, `:11` (`0.10 = 1e-1`), `operators-neg.sw:70`
  (`-1.5 + 1.5 == 0.0`), and in std e.g. `Float/Theory.sw:2396` (`0.1 + 0.2 == 0.2 +
  0.1`), `:6024`. About 6 in examples; perhaps half of std's 68 **[inferred]**.
- **Would fail, because the double's answer is written down**:
  `float-operations.sw:8` (`0.1 * 3.0 = 0.30000000000000004`), `float-literals.sw:45`,
  `rat-literals.sw:53`, `docs/guide/examples/values.sw:114`.
- **Would fail, because they test what only a double has**: minus zero
  (`float-operations.sw:52`, `-0.0 < 0.0`; `float-literals.sw:52`; `Float/Float.sw:711`,
  `:736`; 29 of std's literal-only conjuncts mention `-0.0`), `%` (`float-operations.sw:12-13`;
  `Rat` has no remainder), and a method on a literal (`float-literals.sw:7-14`,
  `(80281.87).bits`, seven tests; `negative-arguments.sw:31-32`, `-2.5.floor`).
- **Reject examples that would be accepted**: `examples/reject/float-rfl-rounding.sw:6`
  (`theorem notPointThree: 0.1 + 0.2 = 0.3 := byComputing`, which becomes true) and
  `rat-literal-untyped-decimal.sw` (already fixed by step 1 alone).
- **Printed output**: no example interpolates a decimal literal (`${…}` with a decimal:
  0 lines), and `examples/goals` has no decimals, so no output or goal snapshot changes.
- **Loops where speed matters**: none. The roguelike uses no `Float` and no decimals;
  AoC mentions `Float` on 7 lines, none with a literal.

What this shows: the flip would not touch one line of program code in the repository.
It reaches literal-only expressions, and those are almost all `Float`'s own tests, which
are about `Float` and should say so. Migration doesn't count (D2303); I give the counts
because they describe the end state too. A decimal's type will be decided by a default
only where a whole expression is literals.

## 3. What other languages do, checked

rat-literals.md §2 has the table. Added or checked today for this question:

- **Raku** makes the exact reading the default and marks the other by *syntax*: `42.0`
  is a `Rat`, and "the letter e is required even if the exponent is zero, as otherwise
  you'll get a Rat"; `42e0` is a `Num` (a double). `.1 + .2 == .3` is `True`;
  `.1e0 + .2e0 == .3e0` is `False`. So the sketch's "scientific notation stays Float" is
  Raku's rule **[cited, 1]**. A `Rat`'s denominator is limited to 64 bits, and "on
  overflow of the denominator during an arithmetic operation a Num (floating-point
  number) is returned instead" **[cited, 2]**. That fallback is a dynamic variable,
  `$*RAT-OVERFLOW`: "By default, it is set to Num, meaning it will revert to using
  (lossy) floating point"; it can be set to `FatRat` (grow without limit), `Failure`,
  `Exception` or `CX::Warn` **[cited, 3]**. The default is exactly what D2543 forbids: a
  limit that chooses a different answer. The docs' own reason for it: "the higher the
  precision the larger the performance penalty" **[cited, 1]**.
- **Pyret** has exact numbers and rough numbers. "Exactnums can be integers, fractions
  represented with a solidus, or decimals, with an optional exponent": `0.5` is `1/2`,
  and `6.022e23` is exact too, so Pyret has *no* exponent exception. A rough number is
  written and printed with a tilde (`~0.5`), "If either of the values in an arithmetic
  operator is a Roughnum, the result is a Roughnum", and "trying to compare Roughnums
  for equality throws an error". `num-sqrt` gives an exact answer for a perfect square
  and a rough one otherwise **[cited, 4]**. Pyret's exact numbers never fall back; they
  grow.
- **Haskell** is the closest precedent for a default chosen by type. `0.5` is
  `fromRational` at any `Fractional` type; if the type stays ambiguous, the module's
  `default` declaration is tried in order, and with none it is `default (Integer,
  Double)`. A variable is defaultable only if it "appears only in constraints of the
  form C v", at least one class is numeric, and all are from the standard libraries.
  "Only one default declaration is permitted per module, and its effect is limited to
  that module", and `default ()` turns defaulting off **[cited, 5]**. So Haskell lets a
  module write `default (Integer, Rational)` and get exactly the flip, per module.
- **Scheme and Racket**: a constant with a decimal point or exponent is inexact; `#e`
  forces exact (`#e0.5` is `1/2`). The Racket guide's warning, with its timing: summing
  `1/x` for `x` to 2000 exactly took 43 ms of CPU against 0 for `1.0/x`, and
  "computation with ... non-integer exact numbers can be much more expensive"
  **[cited, 6]**.
- **Python**: `0.1` is a double ("the decimal floating-point numbers you enter are only
  approximated"), `0.1 + 0.1 + 0.1 == 0.3` is `False`, and `decimal` and `fractions` are
  modules you ask for **[cited, 7]**.
- **Lean 4**: `0.5` is `OfScientific`, exact at `Rat`, with `Float` the default instance
  (rat-literals.md, sources 4 to 6).

Testing the orchestrator's sketch against these:

- "Pyret and Raku did this deliberately": true. But both also **print** exact numbers as
  decimals where they can, so the user who writes `0.5` sees `0.5` back. Raku's docs
  show a rational `1/3` printed as `0.333333` **[cited, 8]** (lossy; we wouldn't);
  Pyret's exact printing I did not verify **[unverified]**. A flip that printed `1/2`
  for `0.5` would be harsher than either. Hence D4005.
- "`1e-3` stays Float (Raku's rule)": verified for Raku, false for Pyret. Raku needs it
  because the literal's spelling is its only way to ask for a double. Stitchwort has the
  expected type for that **[inferred]**, so the exception isn't needed; §5 argues
  against it.
- "A proof language shouldn't default to a type with no laws": overstated. `Float` has
  7,528 lines of proved theory (`crates/elab/src/std/Float/Theory.sw`): monotonicity,
  exactness conditions, rounding bounds. What it lacks is the *ring* laws: `+` isn't
  associative, so `algebra` can't work on it, and a literal equation is true or false
  by the accident of rounding. The fair version: a literal-only statement should mean
  what its digits say.
- "Heavy numeric code without a `Float` anywhere silently slows": true but nearly
  empty in practice, since every `def`'s parameters and result are typed. It needs a
  computation made of literals and untyped `let`s, or generic code called on literals.

## 4. The design

### 4.1 A decimal waits for its type (step 1, whatever the default)

**The problem.** `let h := 0.5` then `r + h` fails with `r: Rat`, and works with
`let h := 5`. Two kinds of number literal follow two rules.

**The change.** A decimal with an unknown type is queued exactly as a whole numeral is:
`check_decimal` at `Class::Unknown` queues an item like `Number` (`numbers.rs:457`), and
`infer_decimal` makes a fresh unknown as `infer_number` does. When the type becomes
known it is checked there (`Float`, `Rat`, a `new` type over either, or the usual
mismatch). In a group, a decimal is a bare literal like any other, so the ladder's
step 2 ("a decimal makes it a `Float`") and SW-6226's speculative `rat_leaf_decides`
both go: the operands without literals decide, in the ordinary passes. A whole numeral
in the same group follows the group's type as now (`1 + 0.5`).

The one new piece is the default at the end. It needs its own rung, tried before
`Nat`'s: in `let a := 1; let b := 0.5; a + b` both literals wait on one unknown, and it
must become the decimal's default, since `0.5` can't be a `Nat`. So `Priority` becomes
`FieldNames, Decimal, Nat` (`queue.rs:229`). The default is recorded as `Nat`'s is, so a
later mismatch says "this type became `Float` because of the literal `0.5`" (or `Rat`).

**What it should do.** `rat-literal-untyped-decimal.sw` moves to accept;
`List.sortWith [2.5, -1.0] Float.ieeeLe` still works (the list's elements wait for the
function, `examples/accept/sort-on-subset.sw:30`); every other example is unchanged.
Terms of accepted programs should not change, so no hash moves **[inferred]**; the lane
checks the hash snapshots.

A method on a bare decimal (`(2.5).floor`, `-2.5.abs`) looks in the namespace of the
default type, as a whole numeral's receiver is `Nat` (`crates/elab/src/dot.rs:2776`).
How a method on a `let`-bound unknown (`let x := 0.5; x.bits`) behaves I didn't trace;
it should do what `let n := 5; n.toText` does, and the lane tests both.

### 4.2 The default, if flipped (step 2)

**The problem.** With step 1 in, the remaining question is only what the last rung
says. Today's answer makes `0.1 + 0.2 == 0.3` false and `0.1 * 3.0 =
0.30000000000000004` a theorem, in expressions where nobody asked for doubles.

**The change.** The `Decimal` rung's default is `Rat`. Everything else follows from
rules that exist:

- **Anything `Float` in sight wins**, because it is found before defaulting: an
  annotation, a parameter or field type, a `Float` operand (`x + 0.5`), a `Float`
  function's argument (`Float.sqrt 2.0`), a result compared with a `Float`
  (`Float.round 2.5 = 3.0`), a `new` type over `Float`, a parameter default
  (`(start: Float := 0.0)`).
- **Literal-only arithmetic is exact**: `0.1 + 0.2`, `1.5 * 4`, `7.0 / 2` (that is
  `7/2`; `/` is `Rat.div`). `1 / 2` with no decimal is still `Nat` division, 0, with
  SW-6228's lint.
- **`%` in a literal-only expression with a decimal is an error**, today's "`%` isn't
  defined on `Rat`" (`numbers.rs:172`), with a new note: "write `(5.5: Float)` for a
  `Float`". The operator doesn't steer the default: an expression's type shouldn't
  flip because one operator was added (rat-literals.md, pitfall 3).
- **`-0.0` and `1.0 / 0.0`**: at `Rat` these are `0` and (by total division) `0`, not
  minus zero and infinity. A lint for a literal `-0.0` that ends up a `Rat` ("a `Rat`
  has no minus zero; write `(-0.0: Float)`"); division by a literal zero is already
  SW-6228's lint.
- **Mismatch notes** name both ways out: `n + 0.5` with `n: Nat` says `n.toRat` or
  `Float.ofNat n`. The note "a decimal or exponent literal is a `Float`"
  (`numbers.rs:344`) is reworded.
- **Never a fallback.** A `Rat` stays a `Rat` however large it grows; nothing converts
  it to a `Float` except a conversion the user writes (D2543, and rat-literals.md's
  "calls I made").

**Where a default is visible** (the sketch's "some visible note"): the literal's hover
says `Rat`, as it says `Nat` for a defaulted whole numeral; a type error downstream
carries the "became `Rat` because of the literal" note; and the value prints without a
double's noise. I don't propose a warning on every defaulted decimal: it would fire on
exactly the tests and one-liners the flip is for.

### 4.3 The exponent question (B against C)

Option B keeps `1e-3` a `Float` by default, as Raku does. I recommend against it:

- It is a second rule about the same thing, and it reintroduces step 2 for one kind of
  literal: `0.1 + 0.2 + 1e-9` would be a `Float` expression because of its last term.
- `0.001` and `1e-3` would have different types. Pyret, the other language that
  flipped, reads both exactly.
- What it would buy is that `Float`'s tests of extremes (`5e-324`, `1.7976931348623157e308`;
  23 of std's 68 literal-only conjuncts have an exponent) need no annotation. That is
  migration.
- Without it, `1e400` with no type is a `Rat` (a 401-digit whole number), not today's
  "too large for a `Float`" error; the error still fires wherever a `Float` is
  expected. The limit on a `Rat` exponent stays (100,000, `numbers.rs:671`), an error.

### 4.4 Printing

**The problem.** Under the flip, `IO.print "${2.5}"` would show `5/2`. The user wrote a
decimal and gets a fraction back. Both languages that flipped avoid this.

**The change** (D4005). A `Rat` whose denominator has no prime factor but 2 and 5 has a
decimal form that ends; print it that way, in full: `0.3`, `2.5`, `-0.75`, `0.125`.
Whole numbers stay `5`; everything else stays `1/3`. Never rounded, never an ellipsis.
Under the flip each form reads back as the same `Rat` with no annotation (`0.3`
defaults to `Rat`; `1/3` needs the expected type, as now). Goals and hovers (SW-6227,
not started) follow the same rule.

This reverses rat-literals.md §7's "one form always", which was right while a decimal
defaulted to `Float` (a printed `0.3` would have read back as a double). It only makes
sense with D4004 yes. A `Float` still prints as it does (`0.30000000000000004`,
`Float.toText`, `Float.sw:307`), so the two can look alike in output: `0.5` the `Rat`
and `0.5` the `Float`. Hovers tell them apart; I accept that, as Raku does.

A long decimal form is possible (`1/2^200` has 200 digits); it is exact, so it prints.

### 4.5 Speed

Nothing measured; these are estimates to size the risk.

- One `Rat` addition is three multiplications of big integers, a gcd and two divisions
  (`Rat.add` through `Rat.fraction`, `Rat.sw:256`), in library code, against one machine
  instruction. For small values, expect a hundred times slower or worse **[estimate]**;
  Racket's guide measured 43 ms against 0 for 2,000 exact divisions and additions.
- Growth is the real hazard, and it depends on the operation. Adding and subtracting
  decimals keeps the denominator a power of ten no larger than the longest literal's:
  sums of prices never grow. Multiplying adds the digit counts. Squaring in a loop
  doubles them: `x := x * x` from `0.1`, thirty times, has a denominator of
  10^(2^30), about a billion digits, and will not finish, where a double answers at
  once (with 0). Dividing by 3 or 7 brings in other primes, and sums of such fractions
  grow as in the Racket example.
- How this ends: at check time (`byComputing`, tests) the evaluation budget stops it
  with a resource error; at run time it is slow or runs out of memory. Neither is a
  different answer.
- Who can hit it: only code where no type was ever written, so a `def` with typed
  parameters can't. A playground loop of literals can.

### 4.6 JavaScript, exports, the playground

- An `export def` states its parameter and result types (`examples/extract/float-times.sw:26`),
  so a default never crosses the boundary: a `Float` is still a JS `number`
  (`crates/js/src/exports.rs:349`), and nothing here changes what SW-6230 has to settle
  about `Rat` at exports.
- Compiled code that defaulted to `Rat` runs on big integers in JS, as `Nat` and `Int`
  do **[inferred]**.
- The playground's samples contain no `Float` (`web/index.html`: 0 mentions). A visitor
  typing `0.1 + 0.2` gets `0.3` with D4005, `3/10` without.

### 4.7 Loading

A decimal literal would make its file depend on `Std.Rat` as well as `Std.Float`
(`module.rs:4867`), since either may be chosen. `Rat/Rat.sw` is 612 lines with its
lemmas; `Rat/Field.sw` shouldn't be needed. The load cost isn't measured; the lane
reports it, and if it matters it is the loader's problem (D3976, D3977), not a reason to
change the language.

### 4.8 The formatters

No token, operator or grammar rule changes: a decimal is lexed as it is today
(`crates/syntax/src/lexer.rs:769`), and only its elaboration differs. `crates/fmt`
(frozen, D3677) and `tools/fmt` are untouched, and nothing moves into or out of a
proved slice. `tools/fmt`'s 13 decimal lines are all source text inside strings
(`MustAccept1.sw:144-162`, `Grammar1.sw:171`), and say `Float` in their own
annotations, so its tests and proofs don't change **[read]**.

## 5. The options

| | A: today (D4001) | D: wait, default `Float` | B: wait, default `Rat`, `1e-3` a `Float` | C: wait, default `Rat`, no exception |
|---|---|---|---|---|
| `let h := 0.5` then `r + h`, `r: Rat` | error | works | works | works |
| `test := 0.1 + 0.2 == 0.3` | fails | fails | passes | passes |
| `theorem: 0.1 + 0.2 = 0.3` | false | false | by computing or `algebra` | same |
| `let x := 0.1`, never used at a type | `Float` | `Float` | `Rat` | `Rat` |
| `1e-3`, nothing says | `Float` | `Float` | `Float` | `Rat` |
| `0.1 + 1e-9`, nothing says | `Float` | `Float` | `Float`, because of one term | `Rat` |
| `${0.1 + 0.2}` | `0.30000000000000004` | same | `0.3` (D4005) or `3/10` | same as B |
| Any code with a `Float` in sight | `Float` | `Float` | `Float` | `Float` |
| Rules a user must know | decimals are `Float`; except beside a `Rat` operand | literals wait; decimals default `Float` | literals wait; decimals default `Rat`; exponents default `Float` | literals wait; whole ones default `Nat`, others `Rat` |
| Ladder step 2 and `rat_leaf_decides` | kept | removed | kept for exponents | removed |
| Literal-only loop of multiplications | instant, approximate | same | can be very slow | can be very slow |
| Like mainstream languages | yes | yes | no | no |

**A** has nothing to recommend it over D: D accepts strictly more programs and has one
rule fewer.

**D** is the conservative end state: familiar, no speed surprise, and its one cost is
that literal-only statements are about doubles. That cost is real but known, and
documented (`docs/guide/examples/values.sw:114`).

**B** has the benefits of C with an extra rule whose only lasting effect is a type that
depends on spelling.

**Recommendation: C**, with D4005. The reasons, in order:

1. What the default governs is literal-only expressions (§2), and in Stitchwort those
   are mostly tests and theorems. There, "the number you wrote" is the right meaning,
   the ring laws hold, and `algebra` works. A double's answer is right when the
   program is *about* doubles, and then a `Float` is in sight.
2. Asking for a `Float` is cheap and already idiomatic: every `Float` program in the
   repository does it through its signatures, without one extra annotation.
3. The rule is the shortest of the four: a literal waits for its type; left alone, a
   whole number is a `Nat` and one with a point or exponent is a `Rat`.
4. The mainstream expectation it breaks is weaker here than elsewhere: a newcomer
   already meets `Nat` as the default, `7 / 2 = 3`, and no implicit conversions.

**What it costs.** Unfamiliarity, and a doc burden: the guide's `Float` section must
open with "say `Float`". `Float`'s literal-only tests need `Float` said once each
(about 25 places in examples, about 25 tests in std), and some of them would pass
silently as `Rat` tests if missed (§2), so the migration lane must go through the list
rather than fix what goes red. Untyped literal loops can be very slow (§4.5). A second
dependency for files with decimals (§4.7). `Rat` needs its conversions sooner (SW-6229:
`toFloat`, `Float.toRat`, `floor`, `abs`), because code will now arrive at a `Rat` by
default and want out.

**What it rules out.** A later "fall back to `Float` when it gets big" (D2543 already
does). A `~0.5` rough-number syntax isn't needed and isn't proposed. It does not rule
out a per-module default later, Haskell's `default`, if `Float`-heavy modules find the
annotations tiresome; I don't propose one now, since no file in the repository would
use it.

## 6. How we'd know

- Step 1: `examples/accept/rat-literals.sw` gains `def addHalf (r: Rat): Rat := let h :=
  0.5; r + h`; the reject example is removed; a new reject example for a `let`-bound
  decimal used at both `Rat` and `Float`, whose message names the literal; hash
  snapshots unchanged.
- Step 2: `test "tenths" := 0.1 + 0.2 == 0.3` and `theorem tenths: 0.1 + 0.2 = 0.3 :=
  byComputing` with no annotation; `(0.1 + 0.2: Float) == 0.30000000000000004`;
  `Float.sqrt 2.0 * 0.5` and `let h := 0.5; Float.sqrt h` are `Float`s; `1e-3 ==
  0.001` passes at `Rat`; `5.5 % 2.0` alone is the `%` error with the new note; the
  trip journal project and `float-playlist.sw` check unchanged.
- D4005: `"${0.1 + 0.2}" == "0.3"`, `"${(1 / 3: Rat)}" == "1/3"`, `"${(5: Rat)}" ==
  "5"`, `"${(1 / 8: Rat)}" == "0.125"`.

## 7. Calls I made

- Step 1 (decimals wait) goes ahead whatever D4004's answer: it is the behaviour
  rat-literals.md described and D4001 was answered on, and it accepts more programs
  without changing any.
- The default has its own rung, before `Nat`'s, and uses the existing "became … because
  of the literal" note.
- An operator never steers the default: `%` beside an untyped decimal is an error with
  a note (under C), not a silent `Float`.
- No warning on each defaulted decimal; a lint only for `-0.0` ending up a `Rat`.
- A file with a decimal depends on both `Std.Float` and `Std.Rat` (under B or C).
- No per-module `default` declaration, no `~` syntax, no fallback of any kind.
- Internal names (`Tok::Float`, `Expr::Float`) stay; they name the token's shape.
- If D4004 is yes and D4005 is no, SW-6229's `Rat.toDecimalText` moves up beside
  stage 2, since it becomes the only way to show a defaulted decimal as one.

## 8. Questions for Matt

- **D4004: When nothing says its type, is a decimal a `Rat` (exact), with any `Float`
  in sight still making it a `Float`, and no exception for `1e-3`?** [rec: yes, with
  moderate confidence. In the repository this changes no program code, only
  literal-only tests and theorems, where exact is the right meaning: `0.1 + 0.2 ==
  0.3` becomes true. It costs familiarity, an annotation on `Float`'s literal-only
  tests, and slow untyped literal loops (never a wrong or approximated answer). "No"
  leaves option D: decimals wait for their type, which fixes `let h := 0.5`, and
  default to `Float` as you answered in D4001. The variant with `1e-3` staying a
  `Float` (Raku's rule) I'd turn down: it makes the type depend on spelling.]
- **D4005 (only if D4004 is yes): Does a `Rat` whose decimal form ends print as that
  decimal (`0.3`, `2.5`), other fractions as `1/3`, whole numbers as `5`?** [rec: yes.
  Otherwise `${2.5}` prints `5/2`. It is always exact and reads back as the same
  `Rat`. It replaces rat-literals.md's "always `3/4`", and it means a `Rat` and a
  `Float` can print alike.]

## 9. Tickets to file

In order. Stage 1 doesn't wait for Matt; stages 2 to 4 wait for D4004, stage 3 for
D4005.

1. **Decimals wait for their type** (Opus: core elaborator, the ladder; 60 min).
   `check_decimal` and `infer_decimal` queue at an unknown type; a `Decimal` default
   rung before `Nat`, defaulting to `Float`; remove step 2 and `rat_leaf_decides`; the
   defaulted-literal note for decimals; decimal receivers. Docs: `docs/syntax.md` "Rat
   literals" and the guide's chapter 2 paragraph. Tests: `rat-literals`,
   `float-literals`, `float-operations`, `float-minus-leaf-with-literal`,
   `sort-on-subset`, `negative-arguments`, `operators-neg` and the five
   `rat-literal-*` reject examples by name; the hash snapshots; a check of
   `examples/projects/accept/trip-journal`. Replaces the reject example
   `rat-literal-untyped-decimal.sw`.
2. **Flip the default to `Rat`** (Opus; 60 min; needs D4004 yes). The rung's default;
   both library references for a decimal (`module.rs:4867`); the `%` note; mismatch
   notes naming `.toRat` and `Float.ofNat`; reworded "is a `Float`" messages. Go
   through §2's list of literal-only places in `examples/` and
   `docs/guide/examples/values.sw` one by one, saying `Float` where the test is about
   doubles, including those that would still pass. Docs: `docs/syntax.md`, guide
   chapters 2 and 6 ("say `Float`" first in the `Float` section). Same named tests as
   stage 1, plus `float-rfl-rounding` (rewritten to stay a reject) and the term hash
   snapshots re-recorded. Reports the load cost of the `Rat` dependency.
3. **`Rat` prints ending decimals as decimals** (Sonnet; 30 min; needs D4005 yes).
   `Rat.toText`, its lemmas if any mention the form, docs, the four tests in §6. SW-6227
   (goals and hovers) follows the same rule; note it on that ticket.
4. **Std `Float`'s literal-only tests say `Float`** (Sonnet; 45 min; with stage 2, same
   batch). About 25 tests in `Float/Theory.sw` and three in `Float/Float.sw`
   (`:711`, `:736`); each checked by reading, not by what fails. Test: `check --std` of
   the two files.
5. **Lint: `-0.0` that ends up a `Rat`** (DeepSeek; 30 min; after stage 2). One accept
   and one lint example.
6. **SW-6229** (`Rat` conversions) moves from backlog to next if D4004 is yes: `toFloat`,
   `Float.toRat`, `floor`, `abs`, and `toDecimalText` if D4005 is no.

If D4004 is no, only stage 1 is filed, and SW-6229 stays where it is.

Not covered: how `Rat` arithmetic performs in the kernel's evaluator against the
native one (nothing was run); Pyret's exact printing (unverified); whether a method on
a `let`-bound literal of unknown type resolves today (stage 1 tests it); GHC's
extensions to defaulting beyond the 2010 report.

## 10. Sources

Read on 7 December 2026.

1. Raku documentation, "Numerics" (`42.0` a `Rat`, `42e0` a `Num`; `.1 + .2 == .3`;
   the precision and performance remark). <https://docs.raku.org/language/numerics>
2. Raku documentation, `Rat` (64-bit denominator; a `Num` returned on overflow;
   `FatRat`). <https://docs.raku.org/type/Rat>
3. Raku documentation, "Variables", `$*RAT-OVERFLOW` (default `Num`; `FatRat`,
   `Failure`, `Exception`, `CX::Warn`). <https://docs.raku.org/language/variables>
4. Pyret documentation, "Numbers" (Exactnums and Roughnums; decimals "with an optional
   exponent" are exact; the tilde; contagion; equality on Roughnums is an error;
   `num-sqrt`). <https://pyret.org/docs/latest/numbers.html>
5. Haskell 2010 Report, §4.3.4 (defaultable variables; `default (t1, …, tn)`; one per
   module; `default ()`; `default (Integer, Double)` when absent).
   <https://www.haskell.org/onlinereport/haskell2010/haskellch4.html>
6. The Racket Guide, "Numbers" (inexact constants; `#e` and `#i`; the cost of exact
   non-integers; the `sigma` timings). <https://docs.racket-lang.org/guide/numbers.html>
7. Python tutorial, "Floating-Point Arithmetic: Issues and Limitations"
   (`0.1 + 0.1 + 0.1 == 0.3` is `False`; `decimal` and `fractions` as modules).
   <https://docs.python.org/3/tutorial/floatingpoint.html>
8. Raku documentation, `Rational` (an example printing `1/3` as `0.333333`;
   `base-repeating`). The page doesn't state `Rat`'s own `Str` rule; I rely on it only
   for "prints a decimal". <https://docs.raku.org/type/Rational>

In this repository: [rat-literals.md](rat-literals.md) (§2 survey and pitfalls, §4, §7,
its sources 4 to 6 for Lean), `float.md` §2.3 and §2.4, `postponement.md` §5.4 (K4),
and the SW-6226 commit `6a87ff61e`.
