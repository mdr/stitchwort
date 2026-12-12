# AoC 2026 day 9: statement review (spec and draft theorems)

Reviewed at origin/main 112c1ae8c, 12 Dec 2026, before any proof.

- `aoc/src/Aoc/Year2026/Day09/Spec/Spec.sw` ("Spec")
- `aoc/src/Aoc/Year2026/Day09/Proofs/Correct.sw` ("Correct")
- `aoc/src/Aoc/Year2026/Day09/Day09.sw` ("code"), `aoc/src/Aoc/Common/Solver.sw`, `aoc/src/Aoc/Common/Grid.sw`

The puzzle text is not in the repo; the only puzzle wording available was the quotes in the spec's
doc comments, so "matches the puzzle" below means "matches those quotes".

Both namespaces elaborate (a scratch copy checked: 9 open goals, nothing else). The counterexamples
marked "run" were run as tests in a scratch copy of the day; the others are by reading the code.

## Verdict

Not ready to prove as written. Of the nine statements:

- **False: 3** beyond the one already known: `part1Sound`, `isSingleLoopMeans` (both directions),
  and `part1Answers` (only through the missing board well-formedness; true for parsed boards).
- **False, known:** `part2Answers` (stuck pockets). It has a second, separate counterexample (a
  board with no traces) that the search fallback will not fix.
- **`part2Sound`:** not refuted, but false for unparsed boards (same well-formedness gap) and its
  proof cannot go through `isSingleLoopMeans` as stated.
- **Fine:** `connectsMeans`, `otherEndSome`, `joiningConnects` (weak but enough), `printTimeMeans`.

The spec's design is sound: `Supported`/`Possible` is the greatest fixed point of local
elimination, `Joined` captures "exactly two directions", and `SingleLoop` means one closed loop
except for the empty board. The problems are three mismatches between code and spec (F1, F2, F3)
and one structural hypothesis missing everywhere (F4).

## Findings: false

### F1. `part1Sound` (Correct:31) is false: an undamaged trace pointing at nothing

The code trusts an undamaged trace whatever surrounds it: `Board.getCandidateShapes` (code:95)
gives `Set.singleton shape` with no `fitsHere` test, and link constraints exist only between two
unobstructed tiles (code:105). The spec does not: `Supported`'s second disjunct (Spec:64) needs
`¬Connects shape direction` towards a tile that holds no trace, for undamaged traces too. So such a
trace is not `Possible`, and nor is anything next to it: a trace-holding tile with an empty
possible set empties every trace-holding neighbour (first disjunct has no `other`, second fails on
`¬HoldsTrace`), so the whole adjacent group collapses.

Counterexamples (run):

```
-          solvePart1 = Ok 3      spec: nothing Possible, Part1Answer holds only of 0

F-         solvePart1 = Ok 3012   spec: `-` connects Right off the board and `|` connects Down off
|#                                it, so all three collapse; Part1Answer holds only of 0
```

No valid repair exists for these boards, so `part1Answers` is not affected.

Ways to make it true (Matt's, question 1):

- (a) Code: apply `fitsHere` to undamaged traces too, so the candidate set is empty and
  propagation reports "no shape fits" (or, for a tile with no trace neighbours, deduces nothing,
  which is what the spec says). One-line change; the spec stays as it is. The solver then fails on
  boards it answers today, all of them boards with no valid repair.
- (b) Spec: let an undamaged trace keep its shape whatever surrounds it (second disjunct becomes
  "no trace next door, and `¬Connects shape direction` or the tile is undamaged"). Code unchanged;
  `Possible` is then no longer "what a valid repair could have" on malformed boards.
- (c) Give `part1Sound` the hypothesis that a valid repair exists. A condition the puzzle doesn't
  state on a top theorem.

### F2. `isSingleLoopMeans` (Correct:45) is false in both directions

**Right to left, the empty map.** With `shapes = Map.empty`, `Joined` and the reachability clause
hold vacuously, but `isSingleLoop` is `False` (`shapes.min` is `None`, so `loopLength = None ≠ Some
0`). Run: `isSingleLoop Map.empty == False`.

**Left to right, the closing step is never checked.** `follow` (code:153) returns `Loop 1` as soon
as `next == start`, without checking that the start tile connects back towards the tile it was
reached from. Only the start's `ends.one` is used; its other end can point anywhere.

```
77      as a map: (0,0) ↦ DownLeft, (0,1) ↦ DownLeft, (1,0) ↦ UpRight, (1,1) ↦ UpLeft
LJ
```

`isSingleLoop` is `True` (run): from (0,0) down, right, up, then left back onto the start, length 4
= size. `Joined` is false: (0,0) connects Left, where there is no tile, and (0,1) connects Left
into a tile that doesn't connect Right.

`solvePart2` is not wrong because of this: the link constraints reject such a map before the loop
check sees it (`solvePart2 "77\nLJ"` fails in `deduce`, run). But the lemma as stated cannot be
proved, and `part2Sound` would have to get the start's second end from the solver's constraints
instead of from the loop check.

Suggested fix: make the code check the closing step, so the lemma is true as the name says. In
`isSingleLoop`, also require that the walk arrives at the start through its other end (for
instance have `Loop` carry the direction of arrival, or test `shape.ends.other` against the last
step). Then restate with non-emptiness, to match whatever question 2 decides:

```
theorem isSingleLoopMeans ∀ (shapes: Map Position Shape):
    isSingleLoop shapes = True
      ↔ (∃ (position: Position) => position ∈ shapes)
        ∧ Joined shapes
        ∧ ∀ (a b: Position) => a ∈ shapes → b ∈ shapes → Relation.Reaches (Linked shapes) a b
```

### F3. `part2Answers` (Correct:60): a second counterexample, the board with no traces

Known false for stuck pockets. Separately, on a board of obstructions only:

```
#       SingleLoop board Map.empty holds, and it is the only repair;
        solvePart2 = Err "the repaired board isn't a single loop" (run)
```

So `Part2Answer board 0` holds and the code fails. The search fallback won't change this. See
question 2: the spec's `SingleLoop` should probably not count zero traces as a loop.

### F4. Every board theorem is false for a `Board` that `Board.parse` didn't make

`Board` is `{ grid, tileAt }` with `tileAt` any function, and a `Grid` need not be a rectangle. The
code reads tiles through `tileAt` and bounds through `grid.height`/`grid.width`; the spec reads
`board.grid.at`. The theorems quantify over every `Board`.

- `part1Sound`: grid `F7 / LJ` with `tileAt = _ => None`. Every candidate set is empty and there
  are no constraints, so `solvePart1 = Ok 0`; the spec deduces all four, and `Part1Answer` holds
  only of 20060.
- `part1Answers`: rows `[#]`, `[#, ., 7]`, `[#, L, J]` with `tileAt = grid.lookup`. The width is 1,
  so `fitsHere` (through `Grid.step`) sees no neighbours of (1,1) and its candidate set is empty;
  propagation fails, though `F` there is a valid repair.
- `part2Sound`, `part2Answers`: the same boards.

Suggested restatement: one predicate, proved once for `Board.parse` (from `lookupAt` and
`parseGridRectangle`, both already in `Aoc.Common.Proofs`), as a hypothesis of the four board
theorems:

```
def Board.WellFormed (board: Board): Prop :=
  board.grid.Rectangle ∧ ∀ (position: Position) => board.tileAt position = board.grid.at position

theorem parseWellFormed ∀ (input: Text) (board: Board)
    (parsed: Fail.toResult (() => Board.parse input) = Ok board): board.WellFormed
```

Or put the two facts in `Board` as proof fields, so that no theorem needs the hypothesis. Either
way this is an invariant of the data structure, not a condition on the puzzle's boards: every
parsed board has it. (It is still a new hypothesis on top theorems, so it is listed as question 3.)

## Findings: too weak

### W1. `part1Answers` (Correct:37): the hypothesis is sufficient, and the right headline

True given F4. A valid repair is itself a `Supported` family (each tile's one shape; `Joined` gives
`Agrees` towards trace neighbours and `¬Connects` towards the rest), so every candidate set keeps
the repair's shape and propagation never empties one.

It is not the exact condition: the code succeeds whenever propagation empties nothing, which is
roughly "every trace-holding tile has a `Possible` shape" and is strictly weaker than "a valid
repair exists" (locally consistent boards with no global repair also get an answer). Keep the
theorem as stated, since "the board can be repaired" is what the puzzle promises. If a sharper
statement is wanted, prove it as the lemma underneath:

```
theorem part1AnswersLocally ∀ (board: Board) (wellFormed: board.WellFormed)
    (possible: ∀ (position: Position) => HoldsTrace board position
      → ∃ (shape: Shape) => Possible board position shape):
    ∃ (time: Nat) => Fail.toResult (() => solvePart1 board) = Ok time
```

`Part1Answer` itself needs no exists-a-repair hypothesis: `Deduced` is defined on every board, the
`known` map is determined by it, and so the answer is unique wherever it exists. On a board with no
repair it is still well defined (collapsed groups deduce nothing); the code may fail there, which
`part1Sound` allows.

### W2. No theorem ties the local reading to repairs

The spec says the local reading "can force more" than valid repairs, but nothing says it never
forces something wrong. This is true, three lines from W1's argument, and is the sanity check that
`Deduced` is a sound deduction about the real board:

```
theorem deducedInEveryRepair ∀ (board: Board) (shapes: Map Position Shape) (position: Position) (shape: Shape)
    (valid: ValidRepair board shapes) (deduced: Deduced board position shape):
    shapes.get position = Some shape
```

### W3. `joiningConnects` (Correct:21) is one direction only

True, and enough for the soundness of the early-loop pruning only when `from ≠ to`, where the shape
with both ends is unique: the pruning removes "the" closing shape. For `from = to` `joining` still
answers (`joining Up Up = Some Vertical`). Whoever proves `part2Sound` will want:

```
theorem joiningSome ∀ (from to: Direction) (shape: Shape) (apart: from ≠ to):
    Shape.joining from to = Some shape ↔ Connects shape from ∧ Connects shape to
```

### W4. Nothing covers `Board.parse`

The theorems start from a `Board`, so the legend (`'F'` is `DownRight`, and so on) and the two
tables (`Connects`, `basePrintTime`) are checked only by the tests. `printTimeMeans` compares two
copies of the same table, so it can't catch a typo made in both. The `tiny` test uses all six
shapes and its 50104 matches a hand calculation from the spec's tables, which is the evidence
there is. Acceptable; noted so nobody reads `printTimeMeans` as more.

## Findings: too strong

### S1. `part2Sound` (Correct:53) promises uniqueness; the fallback must keep it

`Part2Answer` includes "the only such repair", so `part2Sound` says an `Ok` proves there is no
other single-loop repair. Today that is plausible: `deduce` removes only unsupported shapes, and
`settlePockets` fixes a tile only when every solution of its pocket agrees. Not refuted, not
proved here; the delicate parts are the soundness of `noEarlyLoop`'s propagator against its
`holds`, and chain lengths in `follow`. The coming search fallback must also establish uniqueness
(look for a second solution) or this statement becomes false. If the fallback only finds one loop,
the theorem would have to be weakened, which is a scope question at that point.

## Findings: unclear or naming

- **N1. `SingleLoop`'s doc (Spec:112)** says "so the circuit is one closed loop". True only with
  at least one trace (question 2). With that, the degenerate cases are all excluded: one tile or
  two tiles cannot be `Joined` (each trace needs two different neighbours, and grid neighbours in
  two different directions are different tiles), an open path fails `Joined` at its ends, and
  several loops fail reachability. A finite, connected graph with every degree 2 is one cycle; the
  smallest is the 2×2 `F7 / LJ`.
- **N2. `Linked` (Spec:106)** asks for `Connects shape direction` and `MeetsTowards`; under
  `Joined` they are the same. Harmless, and it makes `Linked` symmetric without `Joined`, which
  helps `isSingleLoopMeans`. Worth a clause in the doc.
- **N3. `Part1Answer`'s doc (Spec:97)** says "every undamaged trace and every deduced damaged
  one". By the definition an undamaged trace counts only if its shape is `Possible`; the same
  thing on a repairable board, not on others. Suggest "every trace whose shape is deduced
  (an undamaged trace's is its own)".
- **N4. `Supported`'s doc (Spec:54)** should say that a tile left no shape empties its trace
  neighbours too, so a contradiction anywhere leaves nothing possible in its group of adjacent
  tiles. That is the intended match for the solver's `Conflict`, but a reader will not guess it.
- **N5. `Deduced`** is also the solver's `Inference.Deduced` constructor. No clash today (it
  elaborates), but the proofs of `part1Sound` will have both in scope. `DeducedShape`, or leave.
- **N6. `positionFactor`** is defined identically in the code and the spec; `Correct` imports both
  with `(..)`. It elaborates; the proof of `printTimeMeans` will need to name each.
- **N7. `otherEndSome`'s `arrivedFrom`** is the end pointing back the way we came (the code passes
  `leaving.opposite`), not the direction of travel. The statement is right; `entered` or `backEnd`
  would say it.

## Checks asked for, in order

1. **Names and docs.** As above: F1, F2, F4 say something other than what is true of the code; the
   rest say what they claim.
2. **Greatest fixed point.** Yes. `Supported` is closed under unions of families (the only use of
   `possible` on the right is positive, under `∃`), so `Possible` is the largest supported family.
   It matches `deduce`: `Propagator.full` on each adjacent unobstructed pair is arc consistency
   with `meets`, which is `Agrees` (an iff, correctly: a neighbour connecting towards a tile that
   doesn't connect back is as wrong as the reverse); the starting candidates are `fitsHere`, which
   is the second disjunct; `settled` is "exactly one candidate", which is `Deduced`. The second
   disjunct handles all three cases: off the top or left (`step` is `None`, the `∀` is vacuous),
   off the bottom or right (`grid.at` is `None`), and an obstruction. The one mismatch is F1.
3. **Exactly two directions.** Yes. Each shape connects in exactly two of the four directions;
   `Joined`'s iff makes a trace connect exactly towards the neighbours that connect back; `Repair`
   puts a trace on exactly the trace tiles and keeps undamaged shapes.
4. **One closed loop.** Yes, except the empty set (N1, F2, F3, question 2).
5. **`part1Answers`' hypothesis.** Sufficient and the natural one; not exact (W1). `Part1Answer`
   needs none.
6. **Weakened, missing, untrue.** F1 to F4, W1 to W4, S1.

## Questions for Matt

1. **An undamaged trace that points off the board or into an obstruction (F1).** The code counts
   it as known; the spec says nothing on such a board is deducible. Recommendation: (a), change the
   code to test undamaged traces like damaged ones. The spec stays the clean statement, and the
   boards affected have no valid repair at all. It does make the solver fail on inputs it answers
   today, which is why it is his call.
2. **Is a board with no traces a single loop (F2, F3, N1)?** Recommendation: no. Add "there is a
   trace" to `SingleLoop` (`∃ (position: Position) => position ∈ shapes`); "a single giant closed
   loop" is not zero tiles, and the code already says so. The other way round is to make
   `isSingleLoop` accept the empty map and part 2 answer 0.
3. **Well-formed boards (F4).** Recommendation: `Board.WellFormed` as a hypothesis of the four
   board theorems, with `parseWellFormed` proved for every parsed board. It is a fact about the
   data structure, not a narrowing of the puzzle's inputs, but it is a condition on top theorems.
