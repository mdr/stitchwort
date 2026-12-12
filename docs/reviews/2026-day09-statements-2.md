# AoC 2026 day 9: second statement review (SW-6693)

Reviewed at ea5914329, 12 Dec 2026, before any proof. Follows
[2026-day09-statements.md](2026-day09-statements.md) (F1–F4, W1–W4, S1, N1–N7), after the changes
made from Matt's decisions on it.

- `aoc/src/Aoc/Year2026/Day09/Spec/Spec.sw` ("Spec")
- `aoc/src/Aoc/Year2026/Day09/Proofs/Correct.sw` ("Correct"), 13 theorems, all `?`
- `aoc/src/Aoc/Year2026/Day09/Day09.sw` ("code"), `Tests/Examples.sw`
- `aoc/src/Aoc/Common/Grid.sw`, `Solver.sw`, `Proofs/GridParse.sw`; std's `Parse.eachLine`, `Parse.pick`, `Text.lines`
- `aoc/src/Aoc/Year2020/Day03/Proofs/{Parse,Complete}.sw`, the model for the parsing statements

The puzzle text is still not in the repo, so "matches the puzzle" means "matches the quotes in the
spec's doc comments". The counterexamples marked "run" were evaluated in a scratch project holding
copies of `Day09.sw` and `Aoc/Common/*.sw`, with the main checkout's release binary; the rest is by
reading the code. Nothing here was proved.

## Verdict

Close. Of the thirteen statements:

- **False: 2.** `part1Answers` and `part2Answers`, on grids that are not rectangles (R1). This is
  what is left of F4: `Board.ofGrid` removed the lookup-table half, but a `Grid` is still not a
  rectangle by construction, and the code reads the board's bounds from the first row. Both are
  true, as far as reading and the runs can tell, for rectangles, which is every parsed board.
- **Not refuted: 11.** `part1Sound` and `part2Sound` hold on ragged grids too, by reading (the
  code fails or agrees there). `part2Answers` on rectangles looks true with the `searchRest`
  fallback (check 3). `parseSketched`, `parseComplete`, `deducedInEveryRepair`, `joiningMeans`,
  `isSingleLoopMeans` and the unchanged layer 1 say what they claim.

Earlier findings: F1, F2, F3, S1, W2, W3, W4 are resolved. F4 is half resolved (R1). N3, N4, N5,
N6, N7 and W1's optional lemma are as they were; one doc comment is now stale (R2).

One question for Matt, at the end: how to close R1.

## Findings: false

### R1. `part1Answers` (Correct:65) and `part2Answers` (Correct:90) are false for a grid that is not a rectangle

`Grid`'s invariants (Common/Grid.sw:146) are `height = rows.length`, `width = firstWidth rows` and
"the first row has a cell". Nothing makes the other rows as long as the first: `Grid.Rectangle` is
a separate predicate, and `Grid.of [[1, 2], [3]]` is a `Grid` (Common/Tests/Grid.sw:79). The
theorems quantify over every `Grid Tile`.

The spec reads tiles with `grid.at`, which works for rows of any lengths. The code reads them with
`grid.lookup` (the same function, `lookupAt`), but `Board.findUnobstructedNeighbour` (code:92)
steps with `grid.step`, which stops at `grid.width`, the first row's length. So in a row longer
than the first, the tiles past the width exist for the spec and are unreachable for `fitsHere`.

Counterexamples (run), both with rows `[#]`, `[#, _, 7]`, `[#, L, J]`, so width 1:

```
#          with `.` at (1,1): ValidRepair holds (F there), and it is the only single loop;
#.7        solvePart1 = Err "no shape fits row 2, column 3"      part1Answers false
#LJ        solvePart2 = Err "no shape fits row 2, column 3"      part2Answers false

#          with `F` at (1,1), no damage at all: the same two errors
#F7
#LJ
```

The same four tiles in a rectangle (`###`, `#.7`, `#LJ`) give `Ok 56096` for both parts (run),
which is the spec's print time by hand (5·1002 + 7·2002 + 11·1003 + 13·2003).

`part1Sound` and `part2Sound` are not affected, by reading: an unobstructed tile past the width
has an empty candidate set (each shape has two ends, and at most `Left` lands inside the width).
If it has an unobstructed neighbour, their link constraint empties something and `deduce` reports
a conflict (`KeepWhere` on an empty cell is `Emptied`, Solver.sw:267), so the code fails. If it has
none, the spec also finds nothing possible there and it touches no other tile; part 2 then fails
in `searchRest`. Rows shorter than the first are harmless both ways: the missing cells are `None`
to `grid.at` and to the lookup table alike.

No parsed board is affected: `parseGridRectangle` gives `Rectangle` for every grid `parseBoard`
returns, and `parseSketched` now states it.

Ways to make the two statements true (Matt's, question 1):

- (a) Code: in `findUnobstructedNeighbour`, step with `position.step` instead of
  `board.grid.step`. The filter after it already asks the lookup table, which is `None` off the
  grid, so the width test is redundant on rectangles; without it the code reads the board exactly
  as the spec does. The code then answers on more grids, not fewer, and no theorem gains a
  hypothesis. Tried in the scratch copy (run): both ragged boards above give `Ok 56096` for both
  parts, and every other board in the list under "Runs" is unchanged. On a ragged grid the solver
  falls back from `grid.numbering` to `Numbering.ofSet` (`storeNumbering`), which is slower and
  means the same.
- (b) Statements: add `(rectangle: grid.Rectangle)` to `part1Answers` and `part2Answers`, and state
  the headline from the input, as 2020 day 3 does (`answersCorrect`: for input the parser reads,
  the answers are the puzzle's). `parseSketched` supplies the rectangle. A new hypothesis on two
  top theorems; it is a fact about every parsed board, not a narrowing of the puzzle's inputs.
- (c) Make `Rectangle` an invariant of `Grid`. A change to `Aoc.Common` that reaches every grid
  day; out of proportion here.

## Findings: unclear or naming

- **R2. `part2Answers`' doc (Correct:88)** still says "False for the code as it stands: the pockets
  alone can get stuck (it needs the search fallback first)". The fallback is in. The doc should
  say what the theorem says (and, under (b), that it is for rectangles).
- **R3. No theorem joins parsing to the answers.** `parseSketched` and the four board theorems are
  separate; 2020 day 3 ends with one theorem from the input text to the answers. Worth adding
  when the proofs are done, under either answer to question 1; under (b) it is where the
  rectangle hypothesis disappears.
- **N3, still open. `Part1Answer`'s doc (Spec:112)** says "every undamaged trace and every deduced
  damaged one". With F1 decided as (a), an undamaged trace that fits nowhere is not counted, and
  the new test is named "a trace pointing off the board isn't counted". Suggest "every trace whose
  shape is deduced (an undamaged trace's is its own, where it fits its neighbours)".
- **N4, still open. `Supported`'s doc (Spec:69)** doesn't say that a tile left no shape empties its
  trace neighbours, so a contradiction leaves nothing possible in its group. That is now the
  behaviour the `-` test pins down, and the match for the solver's `Conflict`.
- **N5, N6, N7, as before:** `Deduced` is also `Inference.Deduced`; `positionFactor` is defined
  twice, identically, and `Correct` imports both; `otherEndSome`'s `arrivedFrom` is the end
  pointing back. None blocks a proof.
- **R4. `Circuit.length` (code:214)** defaults to `tiles.size` but is an ordinary field, so a
  `Circuit` can be built with any length. Only `solvePart2` builds one, with the default. Not a
  statement problem; the proof of `part2Sound` will carry `length = tiles.size` as a fact about
  that one value. A method `circuit.length` instead of a field would remove the question.

## Checks asked for, in order

### 1. Each new or changed statement

- **`joiningMeans` (Correct:27).** True. The six shapes' end pairs are the six two-element sets
  of directions, each once, so for `from ≠ to` exactly one shape connects both, and `Set.find`
  can only return it. The hypothesis is needed (`joining Up Up` answers some shape that connects
  `Up`, and several do) and satisfiable. `joiningConnects` is not implied by it at `from = to`, so
  keeping both is right.
- **`parseSketched`, `parseComplete` (Correct:37, 43).** True, by the same argument as 2020 day
  3's `parseWritten` and `parseComplete`; see check 4. `symbol` (Spec:14) is written from the
  puzzle's legend and is the inverse of the table in `parseBoard` (code:71), so a typo in one is
  caught by the other; all eight symbols are different, so the input sketches at most one grid.
  Run: a symbol outside the table (`FX / LJ`) fails at "line 1, column 2"; a blank line in the
  middle fails; a final line break and `\r\n` endings are read (`Text.lines` drops both, and
  `Sketches` is stated over `input.lines`); the empty input fails ("got no cells"), and no `Grid`
  sketches it, since a `Grid` has a first row with a cell.
- **`deducedInEveryRepair` (Correct:52).** True, on every grid, ragged included (it is about the
  spec only). A valid repair's own shapes are a `Supported` family: towards a direction the shape
  connects, `Joined` gives the neighbour that connects back; towards one it doesn't, a neighbour in
  the repair doesn't connect back either (`Joined` at the neighbour, stepping back to this tile),
  and a neighbour outside the repair holds no trace. A deduced tile holds a trace, so the repair
  has a shape there, which is possible, so it is the deduced one. It says what its name says.
- **`part1Sound` (Correct:59).** Not refuted. With `fitsHere` applied to undamaged traces, the
  starting candidates are the spec's second disjunct for every tile, and the links are `Agrees`.
  An `Ok` means no candidate set with a link was emptied, so the sets at the fixed point are a
  supported family and the largest one; a tile with no unobstructed neighbour has no candidates and
  no links, and nothing possible in the spec. Run: `-`, `.` and `#` give `Ok 0`; `F- / |#` and
  `77 / LJ` fail; two separate rings `F7F7 / LJLJ` give `Ok 112120`.
- **`part1Answers` (Correct:65).** False on ragged grids (R1); true on rectangles, as W1 argued.
  On `#` the empty map is a valid repair and the code answers `Ok 0` (run).
- **`isSingleLoopMeans` (Correct:73).** Not refuted in either direction. `follow` now closes only
  if the start connects towards the tile it is reached from; that end cannot be the end the walk
  left by, because the first neighbour is entered once and left by its other end, so it is the
  start's other end. With the length equal to the map's size every tile is on the walk, each
  entered through one end and left through the other, which is `Joined` and reachability. The
  empty map fails on both sides (`shapes.min` is `None`; the spec side now needs a trace; run:
  `False`). One tile walks into an absent neighbour, two tiles cannot be joined. The new test
  (`77 / LJ` as a map) covers the old counterexample.
- **`part2Sound` (Correct:83).** Not refuted; see S1 under check 2.
- **`part2Answers` (Correct:90).** False on ragged grids (R1); on rectangles see check 3.
- **`follow` and `farEnd` without fuel.** The `decreasing unvisited.size` clauses change no
  statement. `follow` returns `None` on a revisit, which a walk over traces with two ends each
  can only do where the old fuel would have run out.

### 2. Earlier findings

| Finding | Status |
|---|---|
| F1 `part1Sound`, undamaged trace pointing at nothing | Resolved. `getCandidateShapes` filters undamaged traces by `fitsHere`; `-` gives `Ok 0` (test, and run). |
| F2 `isSingleLoopMeans`, both directions | Resolved. Closing step checked (test added); the statement and `SingleLoop` require a trace. |
| F3 `part2Answers` on a board with no traces | Resolved. `SingleLoop` needs a trace, so `#` has no single-loop repair and the theorem says nothing there; the code fails (run). |
| F4 boards `Board.parse` didn't make | Half resolved: R1. The theorems take the grid and the code builds its table with `Board.ofGrid`, so the table always agrees with the grid. The rectangle half remains for the two "answers" theorems. |
| W1 exact condition for part 1 | As before: the stated hypothesis is the right headline; the sharper lemma is optional and not added. |
| W2 local reading against repairs | Resolved: `deducedInEveryRepair`. |
| W3 `joiningConnects` one direction | Resolved: `joiningMeans`. |
| W4 nothing covers parsing | Resolved: `symbol`, `Sketches`, `parseSketched`, `parseComplete`. `printTimeMeans` still compares two copies of one table, and the print times can only be checked against the puzzle by someone with its text. |
| S1 uniqueness through the fallback | Resolved. `searchRest` asks for two solutions and answers only on exactly one, so an `Ok` still means no other single-loop repair: the deduced shapes are in every repair (W2), a pocket's agreed shapes are in every single-loop repair (its restriction to the pocket is one of the pocket's solutions), and the rest is either nothing or the one solution of a finished search. Run: the all-damaged 4×4 board, which has several loops, fails with "more than one single loop completes the board". |
| N1, N2 | Resolved by the "at least one trace" clause; `Linked`'s doc is fine as it is. |
| N3–N7 | Open, minor (above). |

### 3. Does `part2Answers` hold for the code, with `searchRest`?

On rectangles, yes as far as reading can tell; not proved. Take the one single-loop repair S.

1. `deduceShapes` succeeds (W1) and its shapes are S's (W2).
2. Each round of `settlePockets`: S restricted to a pocket satisfies the pocket's problem
   (`fitsHere`, `fitsKnown` since the known shapes are S's, the links, and `noEarlyLoop`, because
   any loop `follow` finds in it is a loop of S and so has the full length). Search is complete,
   so S's restriction is among `found`, and every agreed shape is S's. The count of open tiles
   drops or the function leaves the loop, so it ends.
3. `searchRest` runs when a round settles nothing, over all the open tiles at once. Any solution,
   joined to the known shapes, has every pair of neighbours agreeing and every end at a tile, so
   it is a union of loops. A loop through an open tile has the full length (`noEarlyLoop`). A loop
   of known tiles only would be a closed loop inside S, so it is all of S and there are no open
   tiles. So every solution is a single-loop repair, which is S; and S is a solution. One
   solution, so `Complete [rest]` and the result is S.
4. `isSingleLoop S` is `True` (`isSingleLoopMeans`) and `totalPrintTime` is `printTime`.

The delicate parts for the proof are the ones the first review named: that `noEarlyLoop`'s
propagator only removes what its `holds` rejects (it needs the two walks to reach the gap from
different sides, where `joiningMeans` applies), and the chain lengths in `follow` (a chain's
`length` counts its tiles; `Loop 1` counts the start). `noEarlyLoop.holds` checks only loops
through a tile of the pocket; a short loop of known tiles alone is left to the final
`isSingleLoop`, which is enough for both theorems.

Run: `tiny`, the first example and `larger` are in the tests; a 4×4 board with one `-` and the
rest damaged gives `Ok 136253`; the all-damaged 4×4 fails as above; `.`, `-` fail with "no single
loop completes the board". I did not find a board on which the pockets get stuck and the
fallback then gives the wrong result, and did not search for one systematically.

### 4. Is `Sketches` right, given `Grid`'s invariants?

Yes. `Sketches input grid` (Spec:25) is "each line is its row written with `symbol`" and
`grid.Rectangle`, the same shape as 2020 day 3's `InputWritten`.

- **`Rectangle` is not redundant.** `Grid` does not promise it (R1). Without it `parseComplete`
  would be false: a ragged grid's rows written out are a sketch the parser refuses ("expected n
  cells, as on the first line").
- **Nothing is missing.** The parser's other two demands are a first row with a cell, which every
  `Grid` has (`nonEmpty`), and no empty line, which `Rectangle` with a non-zero width gives. A
  character outside the table is the `symbol` of no tile, so no row matches it.
- **Not too strong.** `parseSketched` concludes the rectangle from `parseGridRectangle`, and it is
  what a caller needs under option (b) of R1. `0 < width` and `0 < height` need not be said: they
  follow from `Grid`'s own fields.
- The doc "every row as long as the first" is `Rectangle` exactly, since `width` is the first
  row's length.

### 5. Anything new

- No hypothesis is unsatisfiable or trivially true. `joiningMeans`' `from ≠ to`, `parseComplete`'s
  `Sketches`, and `deducedInEveryRepair`'s pair of hypotheses all have instances (the tiny board
  for the last).
- No statement is weaker than its name, apart from the stale doc (R2).
- The spec does not copy the code where it matters: `Possible` is a fixed point against the
  solver's propagation, `SingleLoop` is reachability against a walk, `symbol` is the inverse of
  the parser's table. The two copies are `basePrintTime` and `positionFactor`, as W4 and N6 said.
- No statement narrows what the code accepts, and no finding here asks the code to accept less.

## Runs

All through `parseBoard` unless a grid is given; "p1", "p2" are `solvePart1`, `solvePart2`.

| Board | p1 | p2 |
|---|---|---|
| ragged `[#]`, `[#, ., 7]`, `[#, L, J]` | Err "no shape fits row 2, column 3" | the same error |
| ragged `[#]`, `[#, F, 7]`, `[#, L, J]` | the same error | the same error |
| `###`, `#.7`, `#LJ` (rectangle) | Ok 56096 | Ok 56096 |
| `-` | Ok 0 | Err "no single loop completes the board" |
| `#` | Ok 0 | Err "the repaired board isn't a single loop" |
| `.` | Ok 0 | Err "no single loop completes the board" |
| `F-` / `\|#` | Err "no shape fits row 1, column 2" | the same error |
| `77` / `LJ` | Err "no shape fits row 1, column 2" | the same error |
| `..` / `..` | Ok 20060 | Ok 20060 |
| 4×4, all damaged | | Err "more than one single loop completes the board" |
| 4×4, all damaged but `-` at row 2, column 2 | | Ok 136253 |
| `F7F7` / `LJLJ` | Ok 112120 | Err "the repaired board isn't a single loop" |
| `FX` / `LJ` | parse error at line 1, column 2 | |
| `F7`, blank line, `LJ` | parse error at line 2, column 1 | |
| `F7\nLJ\n`, `F7\r\nLJ\r\n` | Ok 20060 | |
| empty input | Err "expected a grid, got no cells" | |

With option (a) of R1 applied to the scratch copy, the two ragged rows become `Ok 56096` for both
parts and every other row is unchanged.

## Questions for Matt

1. **Grids that are not rectangles (R1).** `part1Answers` and `part2Answers` are false for a
   `Grid` whose later rows are longer than its first, which no parsed input is. Recommendation:
   (a), step with `position.step` in `findUnobstructedNeighbour`, so the code reads the board as
   the spec does and the four board theorems stay free of hypotheses, which was the point of
   moving them to the grid. The code then accepts more grids, never fewer. The alternative is (b),
   a `grid.Rectangle` hypothesis on the two theorems with a final theorem from the input text, as
   2020 day 3 has; it is a condition on top theorems, so it is his call.
