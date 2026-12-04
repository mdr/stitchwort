# Consume-once pilot: `W-ARRAY-COPY` on every array-using namespace (SW-5909)

*4 December 2026, consume-once stage 3 (docs/proposals/consume-once.md §6),
the evidence for D3951. Release binary built from `e58374613`. Every check
ran per namespace or per file with `STITCHWORT_JOBS=2 nice -n 19`; every
run-time claim comes from `stitchwort run --machine` and its end-of-run copy
note, which needs at least 10 copies and 10,000 copied elements before it
speaks. "Measured" means I ran it; "estimated" means I reasoned from the
code or from a measured probe of the same shape.*

## Summary

- **Coverage.** 37 files name `Array`: 18 in `aoc/src` (Aoc.Common, 2018
  day 3, 2020 day 15, 2026 day 4), 3 in std (Array, Stride, Graph.Search),
  16 in `examples/`, plus `bench/compare/spectral-norm`, `web/guide/35-arrays.sw`
  and `docs/guide/examples/library.sw`. `games/rogue` and `tools/fmt` have
  none. 2021 day 15 was added as std's only indexed `Graph.Costs` client at
  run time. Std was checked with `check --std --warnings` (without
  `--warnings`, `--std` prints none at all; see Working friction).
- **Q1, how the warning behaves (measured).** 23 change sites in program
  code (outside the warn examples). The warning fires at 4 of them: 2 true
  (one wanted sharing, one real accidental copy) and 2 false (no copy at run
  time). The other 19 are silent: 18 rightly (in place, or a `.copy` already written) and 1 wrongly (std's tests, at 3 elements). The silent ones include all 6 callback
  sites (`foldLeft` with `set`, `push`, `modify`) that consume-once.md §3.2
  expected to be the hard part: the inferred callback summaries work. Every
  AoC day that changes arrays ran with 0 copies. The 12 warn-example
  warnings fire as they should.
- **Probes found more than the repo did.** 3 silent copy shapes (a shared
  record passed to a function that changes its array field, which is how
  `Graph.IndexTable.set` copies; an `Option` captured by a lambda and
  matched inside it; std's tests, which the analysis skips), and confirmed
  a fourth, the caller of a record of functions (consume-once.md §8 finding 3), and 5 false
  positive shapes (a field read with a dot off an owned record, which is
  2020 day 15's; an array in a pair accumulator; `List.map`'s callback; an
  array matched out of an owned list; the field functions of a record of
  functions). Each has a minimal repro below, measured at 3,000 elements.
- **Q2, what an error would refuse.** As inferred today (option B as an
  error): 4 program sites. Of these, 1 needs `.copy` and an exemption (the
  copy is the example's point), 2 need a restructure, and 1 can't be written
  without a copy at all, because every copy-free form of it is a false
  positive. For 2020 day 15, `.copy`, the fix the warning suggests, would
  make the 30-million-turn part 2 quadratic. A declared marker (option C)
  needs a consuming parameter in a function type or a field rule at 15 of
  the 23 sites (estimated).
- **Stability (measured).** The inferred verdict moves with distant code.
  A one-line read added to a higher-order function's body moves the warning
  to every caller's callback, and `g.seen.set` against
  `match g with | { seen, .. }` flips the verdict on the same program.
- **Recommendation: not an error yet.** Keep the warning. Make it
  configurable per project and silenceable per definition, so a project can
  opt in to "error" today. Fix the 8 shapes below, then pilot again. C needs
  a proposal (stage 4) only if the second pilot shows inference stays
  brittle.

## 1. Site table

"B as error" is today's inferred verdict turned into an error. "C" is a
declared `consume` marker on `set`/`push`/`pop`/`modify`/`swap` that is
enforced. "In place" means 0 copies, or too few for the note.

### 1.1 Program code (std, AoC, examples outside the warn fixtures, guides)

| # | Site | Where | Warns | At run time | Class | B as error | C requires |
|---|---|---|---|---|---|---|---|
| 1 | `Array.modify`: `get` then `set` | std Array/Array.sw:156 | no | in place (2018 day 3 `mainArray`, once per claimed square on a 1,000,000-cell array: no note) | correct | accepts | nothing |
| 2 | `Array.swap`: `get`, `get`, two `set`s | Array.sw:162 | no | not run (estimated in place: same shape as 1) | correct | accepts | nothing |
| 3 | std tests: `Array.example.set`/`push`/`pop`/`modify`/`swap`, 8 calls in 5 tests | Array.sw:380-387 | **no**: tests aren't analysed (probe: the same line in a `def` warns *constant*) | copies (3 elements) | silent; intended (the test compares with the original) | 8 refusals if tests were analysed; `.copy` each, or exempt constants | same |
| 4 | `IndexTable.setAt`: `cells.set`, old `cells` only in proofs | std Graph/Search.sw:429 | no | in place (2021 day 15, both parts: no note) | correct (erased uses don't count) | accepts | a consuming *field* of the table parameter |
| 5 | `indexCosts.set` field: `table state cost => IndexTable.set …` | Search.sw:481 | no | in place in 2021 day 15 | unknowable (the same shape in user code warns *callback*: §3.5) | silent, so accepts | consuming parameter in `Costs.set`'s field type |
| 6 | `relaxEdges`: `costs.set best …` | Search.sw:717 | no | in place (2021 day 15) | unknowable (abstract `t`) | invisible: accepts | the same field type |
| 7 | `searchFrom`: `costs.set settled …` | Search.sw:1005 | no | in place (2021 day 15) | unknowable | invisible: accepts | the same field type |
| 8 | `mergeFrom`: read, `set`, pass on | aoc 2026 Day04/Day04.sw:46 | no | in place (`main` on the real input) | correct | accepts | nothing |
| 9 | `push` in a `foldLeft` callback | 2026 Day04/Periodicity/Transform.sw:16 | no | in place (`Periodicity.main`, part 2 at 65,536 elements: no note) | correct | accepts | `foldLeft`'s `f: (consume b) → a → b` |
| 10 | two `set`s in a `foldLeft` callback | Transform.sw:26 | no | in place (same run) | correct | accepts | same |
| 11 | `butterflies … array` (a consuming program function) in a callback | Transform.sw:27 | no | in place (same run) | correct | accepts | same |
| 12 | `counts.modify` in a `foldLeft` callback | 2018 Day03/Fabric.sw:25 | no | in place (`mainArray`, real input) | correct | accepts | same |
| 13 | `Game.say`: `{ …, lastSeen = game.lastSeen.set game.last game.turn }` | 2020 Day15/Day15.sw:52 | **yes**, "doesn't own it" | in place (200,000 turns: no note) | **false** | refused. `.copy` would copy a 30M array 30M times; restructure to `match game with \| { turn, last, lastSeen } => …` (probe: silent, 0 copies) | a rule for a field of a consumed record |
| 14 | `fillSum`: `set` in a `foldLeft` callback | examples/extract/arrays.sw:18 | no | not run (shape of 10) | correct | accepts | `foldLeft` marker |
| 15 | `sharedSum`: `base.set` where every step reads `base` | arrays.sw:24 | **yes**, "captured" | copies (3,000 of 3,000) | true, **intended**: the example tests reading an old version of a JS version array | refused; `.copy` would remove what the example tests, so it needs a per-definition exemption | refused, as under B |
| 16 | `pushPop`: `foldLeft … Array.push` (point-free) | arrays.sw:28 | no | in place | correct | accepts | `foldLeft` marker |
| 17 | `pushPop`: `state.fst.pop`, with `None => state` | arrays.sw:30 | **yes**, "doesn't own it" | copies (3,000) | **true** (real), for a reason the warning doesn't name: the `None` arm keeps `state` | refused, and the obvious fix (`None => (Array.empty, state.snd)`, 0 copies) *still* warns (§3.2), so it needs a restructure into a recursive function (probe: silent) | a consuming pair field in a callback parameter |
| 18 | `bumped`: `arrays.map (array => array.set index 9)` | arrays.sw:44 | **yes**, "callback" | in place (20 arrays of 3,000: no note) | **false** | refused, and **no copy-free form passes**: a hand-written recursion over the list warns too (§3.4); `.copy` adds 20 real copies | `List.map`'s `f: (consume a) → b`, and list elements of a consumed list |
| 19 | `tally`: `modify` in a `foldLeft` callback | docs/guide/examples/library.sw:180 | no | not run (shape of 12) | correct | accepts | `foldLeft` marker |
| 20 | `([5, 6].toArray).set 2 9`, fresh | library.sw:185 | no | — | correct | accepts | nothing |
| 21 | `(board, board.copy.set i 1)` | library.sw:192 | no | one copy, written | intended, already `.copy` | accepts | nothing |
| 22 | `tally` again | web/guide/35-arrays.sw:8 | no | — | correct | accepts | `foldLeft` marker |
| 23 | `(tally [1]).set …`, fresh | 35-arrays.sw:22 | no | — | correct | accepts | nothing |

Read-only array code, with nothing to report: `Aoc.Common.Grid`,
`Array.Stride`, `bench/compare/spectral-norm`, the 2026 day 4 and 2020 day 15
proof files, `readings-any-all.sw`, `stepped-range-omega.sw`,
`time-array-natives.sw`, `reject/time-native-outside-std.sw`.

### 1.2 Warn examples (by design)

`examples/accept/array-copy-*.sw` (9 files) give 10 warnings and
`array-copy-none.sw` none, as their `expect-warning` lines say;
`time-array-last-use.sw` gives 2 (`setThenRead`, `bumpShared`). All 12 are
true copies by construction; I didn't run them. Under B or C all 12 are
refused, as they are meant to be.

## 2. Silent copies (copies with no warning)

None of the AoC runs copied (measured: 2018 day 3 `mainArray`, 2020 day 15 at
200,000 turns, 2021 day 15, 2026 day 4 `main` and `Periodicity.main`, all on
the real inputs). The probes found three silent shapes; the copy counts are
measured at 3,000 elements.

**2.1 A shared record passed to a function that changes its array field.**
No warning at the caller; 3,000 copies.

```sw
type W = { cells: Array Nat, n: Nat }
def W.put (w: W) (i: Nat): W := match w with
  | { cells, n } => { cells = cells.set i 1, n = n }
def viaPut (w: W): Nat := (w.put 0).n + w.n          -- silent, copies
```

`Graph.IndexTable.set` is this shape: a shared table passed to it copies
inside `setAt` (probe `shared index table`, measured 3,000 copies, the note
naming `Std.Graph.IndexTable.setAt`), and nothing warns. Compare
`(a.modify 0 Succ).size + a.size`, which does warn ("used again
afterwards"): array parameters are summarised; record parameters with array
fields are not, at the caller. This is also why site 5 is silent where §3.5's
user-code twin warns.

**2.2 An `Option` captured by a lambda and matched inside it.** 3,000
copies, no warning. The same `match` in a top-level function warns ("doesn't
own it"), so it is the lambda that drops it.

```sw
def optionHeld (n: Nat): Nat :=
  let held := Some (Array.replicate (count := n) 0)
  (List.range 0 n).foldLeft 0 (acc i => match held with
    | Some a => acc + (a.set i 1).size                -- silent, copies
    | None => acc)
```

**2.3 `test` declarations aren't analysed.** `test "t" := (blank.set 1 7).size
== 3` on a constant `blank` is silent; the same expression in a `def` warns
"constant". In the repo this is std's 8 `Array.example` calls (site 3):
harmless at 3 elements, but they are the constant shape consume-once.md §8
finding 2 named.

**2.4 The caller of a record of functions** (consume-once.md §8 finding 3,
confirmed). With `type Table t = { put: t → Nat → t, … }` and an array table,
`fillShared` (which calls `table.put start i` on the same `start` every step)
makes 3,000 copies. The only warning is at the table's `put` lambda, in
another definition, and it is the same whether the caller threads the table
(`fill`, 0 copies) or shares it (3,000). So the warning is right about one
caller and wrong about the other, and says nothing at the line that shares.
This is "unknowable" for inference: only a marker in the field's type can
say it.

## 3. False positives, with minimal repros

Each is measured: a warning, and no note at 3,000 elements and 3,000 steps
(20 arrays for 3.3 and 3.4).

**3.1 A field read with a dot off an owned record** (2020 day 15, site 13;
the same root as SW-5984's time over-charge).

```sw
type G = { turn: Nat, last: Nat, seen: Array Nat }
def G.say (g: G) (n: Nat): G := { turn = g.turn + 1, last = n, seen = g.seen.set g.last g.turn }
-- [W-ARRAY-COPY] … doesn't own it; 0 copies in a foldLeft loop
```

Reading `turn` and `last` into `let`s first doesn't help (still warns, 0
copies); `match g with | { turn, last, seen } => …` is silent with 0 copies.

**3.2 An array in a pair accumulator.**

```sw
(List.range 0 n).foldLeft (pushed, 0) ((array, total) i =>
  match array.pop with
    | Some (rest, x) => (rest, total + x)
    | None => (Array.empty, total))                     -- warns on `pop`; 0 copies
```

The `state.fst.pop` spelling warns too, also with 0 copies. A recursive
`drain (array: Array Nat) (total fuel: Nat)` is silent.

**3.3 `List.map`'s callback.** `arrays.map (array => array.set index 9)`
warns "callback"; no copies. `List.map` hands over the elements of a list
it owns.

**3.4 An array matched out of an owned list.**

```sw
def bumpAll (arrays: List (Array Nat)) (index: Nat): List (Array Nat) := match arrays with
  | [] => []
  | [array, ..rest] => [array.set index 9, ..bumpAll rest index]   -- warns; 0 copies
```

"A field of a value that isn't a record" is treated as not owned, so every
element-wise change of a list of arrays warns. With 3.3, this makes site 18
impossible to write without a warning short of a real copy.

**3.5 The field functions of a record of functions.**

```sw
type Table (t: Type) = { put: t → Nat → t, read: t → Nat → Nat }
def arrayTable: Table (Array Nat) := { put = a i => a.set i 1, read = a i => a.getOr i 0 }
-- warns "callback"; `fill` (a foldLeft threading the table) makes 0 copies
```

It is unknowable rather than wrong (§2.4), but under an error rule it is
refused whatever the callers do. Std's `indexCosts` is the same shape and
doesn't warn (§2.1's gap), so std and user code disagree today.

**A reason that names the wrong cause.** Site 17 is a real copy, but the
warning says "doesn't own it" instead of pointing at the `None => state` arm
that keeps the array. After the right fix the warning stays (3.2), so the
user has no signal that the fix worked.

## 4. Stability of the inferred verdict (measured)

- **A distant body moves the warning.** With a hand-written fold `myFold xs
  acc f` (`[x, ..rest] => myFold rest (f acc x) f`), the caller's
  `(acc i => acc.set i 1)` is silent and in place. Add one read of the old
  accumulator to the fold's body (`let next := f acc x; if acc.size == 0
  then next else …`) and the warning appears *at the caller's lambda*, in a
  definition nobody edited, with 3,000 real copies. As an error, editing a
  library's higher-order function would break the build of every caller. In
  the repo, 8 sites (9-12, 14, 16, 19, 22) rely on `List.foldLeft`'s body in
  just this way (estimated: same mechanism).
- **Spelling flips it.** `g.seen.set …` warns and `match g with | { seen, … }
  => seen.set …` doesn't, on programs that copy equally (not at all). Same
  for `state.fst.pop` against a recursive function.
- **What was stable:** first-order code (sites 1, 2, 8, 20, 21, 23) and every
  `foldLeft` callback in the repo. They gave the same verdict as the runtime
  every time.

## 5. Counts

| | Count | Basis |
|---|---|---|
| Files naming `Array` | 37 (+3 outside the brief's folders) | measured (grep) |
| Program change sites | 23 | read |
| …warned | 4: 2 true (1 intended, 1 real), 2 false | measured |
| …silent and right (in place, or a written `.copy`) | 18 | 11 measured by running, 7 estimated from the same shape |
| …silent and copying | 1 (std tests, 8 calls at 3 elements) | measured statically, copies estimated |
| Warn-example warnings | 12, all as expected | measured |
| Silent shapes found by probes | 4 (§2.1-2.4) | measured |
| False-positive shapes found by probes | 5 (§3.1-3.5) | measured |
| B as error: program sites refused | 4 (+8 if tests were analysed, +12 fixtures) | measured |
| …fixed by `.copy` | 0 cleanly; 1 only with an exemption (site 15); 8 test calls if analysed | |
| …fixed by a restructure | 2 (sites 13, 17) | measured on probes |
| …no copy-free fix | 1 (site 18) | measured on probes |
| C: sites needing the marker in a function or field type, or a field rule | 15 of 23: 8 `foldLeft` callbacks, 3 `Graph.Costs` uses, 2 record fields (4, 13), 1 `List.map` (18), 1 pair field (17) | estimated |
| C: refused outright | 2: site 15 (wanted sharing) and site 3 (constants), unless exempted | estimated |
| C: first-order sites, marker on std's operations only | 6 | estimated |

## 6. Recommendation on D3951

**The problem.** A warning can be ignored, so a project that cares about
O(1) array changes has no way to insist on them. But the inferred verdict
isn't ready to be an error. On the repo's 23 program sites it refuses 2 that
don't copy (measured). In one of those, 2020 day 15, the fix it suggests,
`.copy`, would make part 2 copy a 30M-element array 30M times; the other has
no copy-free form that passes. It misses 4 shapes that do copy, among them a
shared `Graph.IndexTable` (3,000 of 3,000 changes copied in a probe, no
warning). It also moves when a distant function body changes (measured). A
declared marker (C) would be stable, but 15 of the 23 sites (estimated)
need it in a function or field type, mostly `foldLeft`'s callback, where
inference already gets it right.

**The change.**
1. Keep `W-ARRAY-COPY` a warning by default, and give it levels: a
   per-project setting (`check: array-copies: error`, like the existing
   `check: open-goals: error`, or a lint level if it becomes a lint) and a
   per-definition `@[allow]` for intended sharing such as site 15.
   Projects that want the contract opt in now; nothing else changes.
2. Fix the 8 shapes in §2 and §3 (tickets below): record-field
   consumption at callers, captured `Option`, tests, field reads by dot,
   pair accumulators, `List.map`, list elements, and a reason that names the
   arm that keeps the array.
3. Pilot again with those fixed and decide C then. If inference is still
   brittle, write C's proposal (stage 4), with markers in function and field
   types from the first version.

**What it should do.**
- On today's code the setting changes nothing unless a project sets it.
- After the fixes, the refusals on this repo's program code would drop from
  4 to 2 (estimated: sites 15 and 17, both true copies). Every refusal would
  then be a real copy, with `.copy` or `@[allow]` as the answer.
- Silent copies in the known shapes would go from 4 to 1, the record of
  functions (§2.4), which only C can close (estimated).
- The cost of an error would be a build break when a library's
  higher-order body changes (§4). That is acceptable only as an opt-in.

**[rec: not now. Yes to a per-project error level and a per-definition
`@[allow]` as the intermediate step. Decide C after a second pilot, once the
8 shapes are fixed]**

## 7. Findings to file

1. Silent: a shared record passed to a function that changes its array field
   (`viaPut`, `Graph.IndexTable.set`) gets no warning; §2.1. Medium.
2. Silent: an `Option` captured by a lambda and matched inside it; §2.2.
   Low.
3. Silent: `test` declarations aren't analysed, so std's `Array.example`
   tests and any project's tests on constants say nothing; §2.3. Low.
4. False positive: a field read with a dot off an owned record is "not
   owned" (2020 day 15:52); §3.1. Same root as SW-5984; add the repro there.
5. False positive: an array in a pair accumulator (`pop` in a `foldLeft`
   over `(array, total)`); §3.2.
6. False positive: `List.map` callbacks, and arrays matched out of an owned
   list; §3.3, §3.4.
7. Inconsistency: std's `indexCosts.set` lambda is silent, but the same shape
   in user code warns "callback"; §3.5. Probably the same root as 1.
8. Reason: site 17 says "doesn't own it" where the cause is the `None =>
   state` arm; the label should point at the arm that keeps the array.
9. `W-ARRAY-COPY` has no `@[allow]` and no level; `extract/arrays.sw`'s
   `sharedSum` shares on purpose and can only be quietened by changing what
   it tests; §6 change 1.
10. The copy note's threshold (10 copies, 10,000 elements) hides copies of
    small arrays, so a pilot can't measure the std tests or a small fixture.
    A flag to print the count always (`run --copies`) would have settled
    site 3 and the fixtures directly.

## Probe files

The probes were a scratch project (not committed): `Probe.Main`, `More`, `Fix`,
`Silent`, `Wrap`, `Idx`, `Calls` and `Restructure`. The repros above hold the
whole of each shape. A loop of 3,000 steps over a 3,000-element array was
enough to get the copy note.
