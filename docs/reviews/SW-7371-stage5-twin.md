# SW-7371: handler removal stage 5, twin first

What December's specialiser applied to handler removal's twins
([../proposals/handler-removal.md](../proposals/handler-removal.md) §7,
stage 5) would buy, measured on hand-written twins before anything is
built. No compiler change.

## Method

- `main` at `a4c33c4bf3`, release build with `stitchwort-cli/dev`, copied to
  scratch. `python3 -I bench/compare/instructions.py --sw BIN --runs 1`:
  `build --native` once, instructions retired by one run, output checked
  against `expected.txt`. Counts are deterministic (spread 0.00%, as in
  SW-7369). Inputs as `bench/compare/programs.toml`: expressions is Day 18
  of 2020 ×180, scan is Day 3 of 2024 ×200. Gross counts, start-up included
  (start-up of a built executable is small; SW-7369 measured 2.3 to 3.2 G
  for `run --native`, which also compiles).
- New twins, kept beside the others: `bench/compare/expressions-specialised`
  and `bench/compare/scan-specialised` (with `programs.toml` entries in the
  `wide` set and a README row). Each is its mechanical twin with the
  combinators specialised by hand as stage 5 would compile them, and
  nothing more:
  - every combinator copied for the closures it is given (`many` for
    `chainLeft`'s step, `chainLeft` for its operand and operator,
    `recursive` for its body, `between` for its parser, `findAll` and
    `attempt` for `instruction`, `satisfy` for `(== ',')`, `next` for
    `char => True`, `eachLine`, `whole`, `all` and `withFinalLineBreaks` for
    the program's parser);
  - literal lists of alternatives unrolled (`oneOf`'s two parsers in both
    programs; `pick`'s two words in scan, including the note's list of
    words, which becomes a literal);
  - a `Step` or `Option` its caller matches at once not built:
    `optionalFrom`, `optional`, `valueOr`, `manyRound`, `attemptFrom`'s
    `Option (a, Bool)` and `onFound` are branches of their caller.
  - Kept as the library has it: `Parse.State` and its marks, every failure
    noted with `Parse.State.note`, `literal`'s `Parse.Literal` built from
    its text on each try, `natDigits` with its bounds as arguments, the
    lists `many` and `findAll` build (reversed, and folded by
    `Parse.chainFold`), fuel. Day 18's precedence levels stay data (as in
    the plain twin), so `operator`'s `pick` over
    `operators.map (operator => (operator.spaced, operator))` is still a
    list built and searched per try.
- Both new twins print the same answers as the originals on the real inputs
  and on a bad line (`1 + (2`: the same error message).

## Results

Instructions retired, native, one run each:

| program | compiled today | mechanical twin | specialised twin | hand-written (plain) |
|---|---:|---:|---:|---:|
| expressions (×180) | 56.84 G | 43.18 G | **37.95 G** | 13.58 G |
| scan (×200) | 53.19 G | 42.60 G | **36.33 G** | 19.48 G |

| ratio | expressions | scan |
|---|---:|---:|
| compiled / specialised (what stage 5 could buy) | **1.50** | **1.46** |
| compiled / mechanical | 1.32 | 1.25 |
| mechanical / specialised (specialising alone, on plain code) | 1.14 | 1.17 |
| specialised / plain (left after stage 5: the library's data) | 2.79 | 1.87 |

The mechanical twin is ordinary code, so the compiler already runs the
whole optimiser over it, December's specialiser included: its IR has
copies such as `Twin.manyFrom[23][29][32]` and `Twin.chainLeft.%match1[28]`
(`STITCHWORT_DUMP_IR='Twin.*'`). The compiled program's twins are made
after the optimiser (`lower.rs`: `optimize`, then `direct::apply`) and
are never optimised again. So the 56.84 G → 37.95 G splits into:

1. **The optimiser over twins** (compiled → mechanical, 1.32 and 1.25
   times, 13.7 G and 10.6 G). This is the reading of "December's
   specialiser on twins" in the note's narrowest sense: what the existing
   optimiser does to plain code of this shape. It is **[estimated]** as
   that, because the compiled twins and the mechanical twin also differ in
   small ways (the convention's result cells, the residual folds in cold
   code, names of lambdas called through entries); the profile below
   doesn't show any other large difference.
2. **Specialising further** (mechanical → specialised, 1.14 and 1.17
   times, 5.2 G and 6.3 G): literal lists of alternatives unrolled, and
   calls into small combinators (`optionalFrom`, `attemptFrom`) whose
   result is built and taken apart at once. December's specialiser
   doesn't do these today: it copies a function for a known closure, but
   `oneOf` keeps its parsers in a list.

## Where the instructions go

`run --native --profile` (samply, 1 ms), on smaller inputs: expressions
×90 (about 3 s each), scan ×40 (0.5 to 0.7 s). Self time, top rows.

**expressions, compiled** (3.63 s): `Std.Parse.pick.λ68[handled]` 11.0%,
`Std.List.map` 10.5%, `Std.Nat.add.λ48[handled]` 9.2%,
`Std.Parse.oneOfFrom` (the original, not a twin) 8.3%,
`Day18.level[handled]` 7.9%, `Std.Nat.add.λ113` 7.7%,
`Std.Parse.manyFrom.λ39` 4.0%, `operand.λ84[handled]` 3.7%. The machine's
profile of 370 lines shows why: the combinators run as their lambdas'
twins called through entries (`chain.λ87[handled]` 8,122 calls,
`operand.λ82[handled]` 10,702), and the generic `Std.Parse.oneOfFrom`
(12,542 calls) and `Std.List.find` (9,244) still run on every operand and
operator, with closures for each alternative built per try. The
`Std.Nat.add.λ…` rows are parser lambdas under a wrong name (finding 1).

**expressions, mechanical** (2.55 s): `List.map` 12.3%, `pick` 11.9%,
`literalOp` 8.6%, `oneOfFrom` 6.4%, `eachLine` 5.2%, `manyFrom` 5.0%.

**expressions, specialised** (2.93 s wall, fewer instructions; wall time
under load is noisy): `steps` 20.4% (the copied `many` loop, eight
arguments), `List.map` 13.6% (`eachLine`'s, and `operator`'s
`operators.map` on every try), `literalOp` 10.9% (including
`Text.toList` of each word on every try), `operand` 6.5%, `eachLine`
5.4%, `State.note` 3.9%. What is left is the library's data: the words
`pick` builds and turns to character lists on every try, the notes, the
lists `many` builds.

**scan, compiled** (0.71 s): `pick.λ92[handled]` 28.2%,
`findAllFuel[handled]` 14.7%, `instruction.λ123[handled]` 13.9%,
`State.note` 7.4%, `List.find[handled]` 5.5%, `oneOfFrom[handled]` 4.5%,
the original `oneOfFrom` 3.4%.

**scan, mechanical** (0.57 s): `literalOp` 27.5%, `findLiteral` 9.9%,
`State.note` 9.3%, `instruction.λ` 9.0%, `between` 8.3%, `List.map` 6.2%.

**scan, specialised** (0.49 s): `literalOp` 31.1%, `toggle` 12.9% (the
unrolled `pick`), `State.note` 11.5%, `findAllFuel` 10.2%,
`instruction` 10.0%. At most positions of the input all three words fail,
so every position builds three character lists from text, compares them,
and notes two failures: that is half of the remaining time, and it is
library data (`Parse.Literal`, `note`), outside stage 5.

## Prediction and stop line for a build

The twin gain over today's compiled code is 1.50 and 1.46 times, above
the 1.3 bar, so building is worth it. Following the note's rule (a fifth
off for what the twins don't have, stop under half the predicted saving):

| program | today | specialised twin | predicted saving (4/5 of the gap) | prediction | stop above |
|---|---:|---:|---:|---:|---:|
| expressions (×180) | 56.84 G | 37.95 G | 15.1 G | **41.7 G or less** | **49.3 G** |
| scan (×200) | 53.19 G | 36.33 G | 13.5 G | **39.7 G or less** | **46.4 G** |

If it is built in two steps, the first step's own gate, from the
mechanical twin: expressions 56.84 G to **45.9 G or less** (stop above
51.4 G), scan 53.19 G to **44.7 G or less** (stop above 48.9 G).

## Scope and estimate

Two steps, in this order, each measured against its own line above:

1. **The optimiser over twins** (Opus; about 1.5 to 2 hours agent time).
   Run `opt.rs`'s inlining, known-constructor and closure specialisation
   over the twins `direct::apply` makes, so a combinator's twin is copied
   for the twin of the closure it applies (`manyFrom[handled]` for
   `chainLeft`'s step) and a callee's `Done`/`Raised` matched at once by
   its caller goes away. The design question the lane must settle first,
   in a short addition to the note's §7, not by trial: `lower.rs` runs the
   optimiser before `direct` because the optimiser "assumes everything is
   total" while the passes after it "keep every `let`"; the twins of
   `{Partial}` code (SW-7245) must not have a `let` dropped or moved
   across a divergence. Either the second run is restricted to the
   rewrites that keep every `let` (inlining a known call, case of a known
   constructor, copying for a known closure), or the twins are optimised
   only where their originals were pure. Also: the twin allowance (§4)
   must count the copies.
2. **Literal lists of alternatives** (Opus; about 1.5 hours). Copy
   `oneOfFrom[handled]` and `NonEmptyList.find[handled]` (`pick`) for a
   literal list at the call site, unrolled, with the note's list of words
   folded to a constant. This is a specialiser rule on lists, not only on
   closures, so it is new work in `opt.rs`/`specialise.rs`, and it helps
   plain code too (the mechanical twin is 1.14 to 1.17 times slower than
   the specialised one without any handlers in play).

Not in scope: the library's data (notes, `Parse.Literal` as a character
list built from text on each try, `pick`'s word list, marks), which is
what is left over the plain twins (2.79 and 1.87 times); that is the
library's own design, a separate question.

## Findings

1. **Wrongly named lambdas in profiles.** Day 18's parser lambdas show as
   `Std.Nat.add.λ48[handled]`, `Std.Nat.add.λ113`, `Std.Nat.add.λ49` (and
   Day 3 has `Std.Nat.add.λ169`, `λ170`), with call counts that only the
   parser can make (8,122 calls of `λ48[handled]`, the number of
   `Operator.node` calls). A lambda is named after the wrong definition,
   probably one it was inlined through. Profiles that name the wrong code
   mislead every performance lane.
2. **Day 18 runs the generic `Std.Parse.oneOfFrom` and `Std.List.find`**
   (not twins) on every operand and operator, 12,542 and 9,244 calls on
   370 lines; scan runs the original `oneOfFrom` beside its twin too. With
   0 operations routed through the effect runtime these are pure parts the
   twins call (the list of alternatives' closures, built per try), and
   step 2 above removes them; not separately a bug.
