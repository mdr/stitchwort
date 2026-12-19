# SW-7241: mechanical twins of the two parser benchmarks

18 December 2026, Opus, lane A of the compiled-speed rethink
(`docs/proposals/native-performance-rethink.md` §5.1, §6). It answers D4108:
handler removal becomes the main direction for compiled speed if a hand
translation of the real `Std.Parse` parsers, done as the pass would do it,
is 3 times or better than today on both parsers.

## Result

| | today / mechanical, instructions | time | D4108 |
|---|---:|---:|---|
| expressions (2020 day 18) | **3.59** | 4.0 | go |
| scan (2024 day 3) | **3.91** | 4.75 | go |

Both are over 3 on instructions, the decision measure, and further over in
time **[measured]**. By the rethink's §6 rule this is a go for §5.1.

One qualification belongs with the go. If `Std.Parse`'s algorithm is
improved first (§5.2), part of what handler removal would save on scan goes
away with it: with `findAllStarting` in place of `findAll`, scan's ratio is
**2.69** (in the "in between" band), while expressions with first-character
dispatch stays at **3.65** (§5 below). The two changes compose: scan goes
from 50.8 G to 2.4 G instructions with both (21 times).

## Method

As in the rethink §3.3. `stitchwort run --native` with the release binary of
`main` at `19b9459b36` (copied to the lane's scratch folder), on Speedwell at
a load of 40 to 60, so instructions retired decide and user time is rough.
Inputs: expressions is the real `aoc/inputs/2020/day18.txt` repeated 90
times (as in §3.3), scan the real `aoc/inputs/2024/day03.txt` repeated 60
times, one newline between copies; start-up is each version's run on a tiny
input (three lines of day 18; the first 200 characters of day 3), taken off.
Three rounds, interleaved, one run at a time under `nice -n 15`, the median
kept; `/usr/bin/time -l` for instructions retired and user time. Every run
of every version printed the same answers as today's program on the same
input. **Correction (SW-7269, from SW-7250's spike §5):** this method put
both binaries in one project folder, so each run found the other build's
native code cache, ignored it and compiled everything again. For these
ordinary-sized programs that is about 2 G of 155 G, so the ratios stand;
for a program with large bodies it was 40 G. The method to use is in
[docs/performance/log.md](../performance/log.md#measuring-native-code-one-cache-folder-per-binary):
each binary and variant gets its own `--cache-dir`, warmed before the
measured runs. One run was dropped: the first round of the hand-written
expressions probe (28.8 G, 3.5 s), against 8.41 G and 8.39 G in the other
two and §3.3's 6.8 G net; probably a first native compile of that file
under the path it was run from.

## Expressions (`Aoc.Year2020.Day18.main`)

| Version | instructions | user time | against hand-written |
|---|---:|---:|---:|
| today, with `Std.Parse` and its handlers | 78.2 G | 6.92 s | 11.4 / 14.1 |
| mechanical twin (`SW-7241-twins/expressions-mechanical.sw`) | 21.8 G | 1.73 s | 3.17 / 3.5 |
| hand-written, the Lean algorithm (`SW-7238-probes/expressions-pure.sw`, fuel) | 6.86 G | 0.49 s | 1 |

today / mechanical: **3.59** in instructions, 4.0 in time. Of today's
instructions, 72% are the effect machinery (today − mechanical), 19% the
library's algorithm and data beyond what the hand-written version does
(mechanical − hand), and 9% the hand-written work.

## Scan (`Aoc.Year2024.Day03.main`)

| Version | instructions | user time | against hand-written |
|---|---:|---:|---:|
| today, with `Std.Parse` and its handlers | 50.8 G | 3.85 s | 8.66 / 11.3 |
| mechanical twin (`SW-7241-twins/scan-mechanical.sw`) | 13.0 G | 0.81 s | 2.21 / 2.4 |
| hand-written, the Lean algorithm (`SW-7241-twins/scan-plain.sw`, fuel) | 5.86 G | 0.34 s | 1 |

today / mechanical: **3.91** in instructions, 4.75 in time. 74% of today's
instructions are the machinery, 14% the library beyond the hand-written
version, 12% the hand-written work. The hand-written twin took about five
minutes: three prefix tests at each position, else step one character,
over a list of characters.

## 1. What the twins are

Each twin is the real program, unchanged above the parser, with every
`Std.Parse` function it reaches copied in and its handlers removed. Nothing
else was changed: the same alternatives in the same order, the same marks
and resets, the same failure notes (built with std's own
`Parse.State.note`, so `furthest`, `expected` and `messages` evolve as
today), the same literals built from `Text` on every test, the same lists
(`oneOf`'s list of alternatives, `pick`'s pairs, `chainLeft`'s list of
steps then its fold), fuel where the library has fuel, and `eachLine` /
`Parse.all`, `whole`, `end` and `withFinalLineBreaks` around it.

Inlined, one function each: `Parse.expected`, `text`, `nat`, `optional`,
`optionalFrom`, `valueOr`, `oneOfFrom`, `oneOf`, `manyFrom`, `manyRound`,
`many`, `chainLeft`, `between`, `pick` (with `NonEmptyList.find` and
`List.find` copied for the handler), `recursiveFuel`, `recursive`, `whole`,
`eachLine` for expressions; and for scan also `satisfy`, `char`,
`natDigits`, `natDigitsFailure`, `fail`, `attemptFrom`, `attempt`,
`onFound`, `findAllFuel`, `findAll`, `newline`, `extraBlankLine`,
`withFinalLineBreaks`, `all`. `chainFold`, `Parse.State.*`,
`Parse.Failure.describe` and `Parse.allMessage` are pure and called as
they are.

How each part of the handlers became plain code (`Parse.runFrom`'s state
`Parse.State Char` an ordinary argument, threaded through every function):

- `span`, `next`, `literal`: the clause always resumes once, so the
  operation is a call returning `(result, new state)`.
- `mark`, `reset`, `note`: read the state, replace its `at`, or call
  `state.note`.
- `stop`, `fatal`: the clause never resumes; the operation returns
  `Stopped state` or `Fatal message state` from a three-way `Step a`
  (`Done value state` otherwise), and every caller matches and passes it on.
  "What to do next" is the line after a `Done`.
- `runFrom`'s `return` and abortive clauses: a match on the final `Step` in
  `whole`.
- `optionalFrom` and `attemptFrom`, handlers that forward every operation
  to the outer one and catch `stop`: a match on the parser's `Step`,
  `Stopped s` becoming `Done None { s | at = start }`.

Parser arguments (`() → {Parse Char} a`) stay function values, now
`Parse.State Char → Step a`: the twins remove handlers and nothing else.
They don't specialise combinators to their closures, fold constant
literals, or unbox `Step`, the result pairs or the state, any of which a
real compiler might add.

**Recursion.** `Std.Parse` loops only on fuel (`manyFrom`, `recursiveFuel`,
`findAllFuel`), and neither program uses `{Partial}`, so there is no
Partial version to give: the `Partial` cost of §3.3 does not enter these
numbers. The twins keep the library's fuel; the hand-written versions use
fuel too.

## 2. What the remaining mechanical / hand-written gap is

The mechanical twins are 3.2 times (expressions) and 2.2 times (scan) the
hand-written ones. A `sample` profile of each twin (one 6-second sample, a
larger input, cut by `dev/sample_cuts.py`) **[measured]**:

| | expressions twin | scan twin |
|---|---:|---:|
| generated code | 42.8% | 26.3% |
| freeing | 33.8% | 46.8% |
| allocating | 13.4% | 13.7% |
| primitives (`sw_prim`) | 9.8% | 17.5% |
| calling function values | 1.4% (+2.7% under `sw_apply_prepare`) | 0.5% |
| effect runtime | 0% | 0% |

So the effect runtime is gone entirely, closures hardly figure, and what is
left is the library's data and algorithm, built and freed:

- the state: every `advance` builds a new `Parse.State` and `Parse.Mark`
  (both records), and every operation returns a pair; every parser call
  returns a `Step`;
- failed alternatives: in scan, at each of the many noise characters,
  `attempt`, then `oneOf`'s `mul(` test (the literal rebuilt from `Text`),
  a `note` (whose `furthest` has just moved, so its lists are rebuilt),
  a stop and reset, then `pick`'s two literals, its `Literals` list
  (`map .fst`), a note, a stop and a reset, then `next`. The hand-written
  version does three prefix tests. In expressions, `nat` fails before every
  `(`, and `pick` fails (two literals, a note, a reset) at the end of every
  chain;
- lists the library builds: `oneOf`'s list of two alternatives per operand,
  `pick`'s `(Text, Operator)` pairs per operator, `chainLeft`'s list of
  steps and its fold through the returned `node` closures;
- text built on failure: `natDigitsFailure` interpolates its message each
  time a number is too long (scan).

## 3. The November ideas on top

| Variant | instructions | user time |
|---|---:|---:|
| expressions today, `operand` by `Parse.peek` (`expressions-today-dispatch.sw`) | 71.5 G (−8.5%) | 5.33 s |
| expressions twin, `operand` by first character (`expressions-mechanical-dispatch.sw`) | 19.6 G (−9.8%) | 1.42 s |
| scan today, `findAllStarting (m or d)` (`scan-today-starting.sw`) | 6.46 G (−87.3%) | 0.48 s |
| scan twin, the same (`scan-mechanical-starting.sw`) | 2.40 G (−81.5%) | 0.13 s |

- **Scan's `findAll`** applies fully on top: the twin with it is 2.4 G,
  below the hand-written version (5.9 G), because it skips noise with one
  `span` where the Lean algorithm tries three prefixes at every character.
  But it shrinks handler removal's own ratio on scan from 3.91 to 2.69:
  most of the machinery the twin removes was spent rejecting noise, which
  `findAllStarting` stops doing.
- **First-character dispatch** in expressions is worth about 10% either
  way and leaves the ratio at 3.65. November's −63% came mostly from
  dropping `optional`, `mark`, `note` and `stop` around the operator chain,
  which is the machinery handler removal already takes away.
- Both were source changes to the AoC days in November (SW-2492). Taking
  them into the library without new API (first sets for `oneOf`, a
  `findAll` that skips characters no alternative can start with) is §5.2's
  question; this lane doesn't answer it.

## 4. What the translation needed that a pass would find hard

In order of difficulty, for the design note:

1. **Effectful function values.** Every parser argument is a closure
   `() → {Parse Char} a` that the day's code builds and library code runs,
   inside several handlers: in a list (`oneOf`), as `many`'s step, as
   `recursive`'s `self`, as `valueOr`'s fallback, as `onFound`'s
   continuations, and as `chain`'s operator and `level`'s term. The twins
   compile every one to the handler's convention, `State → Step a`. A pass
   can only do that for a closure it knows will run under this handler
   (or under forwarding handlers above it): one made inside the handler's
   copy that doesn't escape the handler's extent. Its type says only
   `{Parse Char}`, not which handler, so this needs an escape check, or the
   specialiser making copies of the closure-taking functions per call site
   so the closures become known functions. In these two programs no such
   closure escapes. This is the part most likely to limit the pass on code
   we didn't write for the purpose.
2. **Nested forwarding handlers.** `optionalFrom` and `attemptFrom` (and in
   other parsers `labelFrom`, `labelWholeFrom`) sit inside `runFrom`,
   re-perform every operation to the outer handler, and catch `stop` with a
   `reset` on the outer state. The pass has to recognise a clause of the
   form `k (Op args)` as forwarding and compose the inner handler with the
   outer one, across function boundaries, since the inner handlers live in
   library functions called with function arguments.
3. **The state-passing handler shape.** `runFrom`'s handler returns
   `state => …` and resumes with `k result newState`. The pass must
   recognise this parameterised-handler pattern; every `Parse` clause is
   either tail-resumptive with a new state or abortive, so the pattern
   covers the whole ability.
4. **Abortive operations.** `stop` and `fatal` never resume, which becomes
   an early return, matched at every call (the `Step` type). The twins
   allocate a `Step` per call; native code could return a flag.
5. **Effect-polymorphic library functions under the handler.** `pick` runs
   `literal` inside `NonEmptyList.find`'s predicate (`{e}`), so `find` and
   `List.find` needed their own copies for the handler, threading the
   state.

Not needed: no clause resumes twice, no continuation is stored, so nothing
here forces the fallback to today's path. Nothing in `Std.Parse` uses
`{Partial}`.

## 5. Limits

- One machine under heavy load (40 to 60), three runs each; instruction
  counts were within 1% across rounds, user times within about 15%.
- The twins are one reading of "what the pass would produce". They are
  conservative where a compiler could do more (closures, unboxing,
  constant literals) and optimistic where the pass must prove something
  (item 1 above: that every effectful closure stays under the handler).
- The hand-written versions build a list cell per character, as §3.3's
  probe does; Lean indexes bytes.
- Profiles are one `sample` each.
