--| Day 3's answers are right: the parser lists the map's trees in reading
--| order (`parseTreesWritten`), each part counts its squares once each
--| (`countsGridAligned`, `countsSquares`), so the answers are the numbers
--| the spec asks for (`part1Correct`, `part2Correct`); and for every text
--| those squares do make a set (`squaresExist`, `gridAlignedSquaresExist`).
--| The work is in the other files here: Corners.sw (a square has exactly
--| one top edge), Counting.sw (the program keeps exactly the top edges),
--| Parse.sw and ReadingOrder.sw (the parser), Lists.sw (lists in order).

namespace Aoc.Year2026.Day03.Proofs
import Aoc.Common (Position, cellAt)
import Aoc.Year2026.Day03 (..)
import Aoc.Year2026.Day03.Spec (..)
import Std (Fail, Iff, List, Nat, Result, Set, Text)

--| `later` is further down than `earlier`, or on the same row and further
--| right.
def ComesBefore (earlier later: Location): Prop := earlier.y < later.y ∨ (earlier.y = later.y ∧ earlier.x < later.x)

--| Each location comes before all those after it.
def InReadingOrder (locations: List Location): Prop := List.Pairwise ComesBefore locations

--| The parser finds every tree, and nothing else, in reading order: its
--| trees are the positions of `Tree` in a grid whose rows the map's lines
--| write out (`parseTreesGrid`), so the grid has a `Tree` exactly where the
--| map has a `#`.
theorem parseTreesWritten ∀ (input: Text) (trees: List Location)
    (parsed: Fail.toResult (() => parseTrees input) = Ok trees):
    (∀ (at: Location) => at ∈ trees ↔ TreeAt input at) ∧ InReadingOrder trees :=
  let (grid, written, same) := parseTreesGrid input trees parsed
  let hashIsTree: ∀ (position: Position) => cellAt (mapRows input) position = Some '#'
    ↔ cellAt grid.rows position = Some Tree :=
    position => rewrite written then treeCell grid.rows position
  rewrite same then
    (
      location =>
        {
          forward = member =>
            let (position, isAt, found) := (memLocationsOf grid.rows Tree location).forward member
            (treeAtCell input location).backward (position, isAt, (hashIsTree position).backward found),
          backward = tree =>
            let (position, isAt, found) := (treeAtCell input location).forward tree
            (memLocationsOf grid.rows Tree location).backward (position, isAt, (hashIsTree position).forward found)
        },
      locationsOfOrdered grid.rows Tree
    )

--| Two ways of saying where the trees are that agree pick out the same
--| squares.
theorem withSameTrees ∀ [isTree otherIsTree: Location → Prop]
    (same: ∀ (at: Location) => isTree at ↔ otherIsTree at)
    [shape: Set Location → Prop] [squares: Set (Set Location)]
    (exactly: ∀ (corners: Set Location) => corners ∈ squares ↔ shape corners ∧ AllTrees isTree corners)
    (corners: Set Location):
    corners ∈ squares ↔ shape corners ∧ AllTrees otherIsTree corners :=
  {
    forward = member =>
      let (isShape, allTrees) := (exactly corners).forward member
      (isShape, at corner => (same at).forward (allTrees at corner)),
    backward = ((isShape, allTrees)) =>
      (exactly corners).backward (isShape, at corner => (same at).backward (allTrees at corner))
  }

theorem countsGridAligned ∀ (trees: List Location)
    (ordered: InReadingOrder trees) (squares: Set (Set Location))
    (exactly: ∀ (corners: Set Location) => corners ∈ squares
      ↔ (IsGridAligned corners ∧ AllTrees (at => at ∈ trees) corners)):
    solvePart1 trees = squares.size :=
  countSquaresCorrect trees ordered levelFinds squares exactly

theorem countsSquares ∀ (trees: List Location)
    (ordered: InReadingOrder trees) (squares: Set (Set Location))
    (exactly: ∀ (corners: Set Location) => corners ∈ squares
      ↔ (IsSquare corners ∧ AllTrees (at => at ∈ trees) corners)):
    solvePart2 trees = squares.size :=
  countSquaresCorrect trees ordered strictlyRightFinds squares exactly

--| Part 1's answer is the number of grid-aligned squares with a tree at
--| every corner.
theorem part1Correct ∀ (input: Text) (trees: List Location)
    (parsed: Fail.toResult (() => parseTrees input) = Ok trees) (squares: Set (Set Location))
    (exactly: ∀ (corners: Set Location) => corners ∈ squares
      ↔ (IsGridAligned corners ∧ AllTrees (TreeAt input) corners)):
    solvePart1 trees = squares.size :=
  let (isTree, ordered) := parseTreesWritten input trees parsed
  countsGridAligned trees ordered squares (withSameTrees (at => (isTree at).symm) exactly)

--| Part 2's answer is the number of squares, at any angle, with a tree at
--| every corner.
theorem part2Correct ∀ (input: Text) (trees: List Location)
    (parsed: Fail.toResult (() => parseTrees input) = Ok trees) (squares: Set (Set Location))
    (exactly: ∀ (corners: Set Location) => corners ∈ squares ↔ (IsSquare corners ∧ AllTrees (TreeAt input) corners)):
    solvePart2 trees = squares.size :=
  let (isTree, ordered) := parseTreesWritten input trees parsed
  countsSquares trees ordered squares (withSameTrees (at => (isTree at).symm) exactly)

--| The squares with a tree at every corner make a set, so the theorems
--| above are about something: there are finitely many sets of four trees.
theorem squaresExist ∀ (input: Text):
    ∃ (squares: Set (Set Location)) => ∀ (corners: Set Location) => corners ∈ squares
      ↔ (IsSquare corners ∧ AllTrees (TreeAt input) corners) :=
  let (squares, exactly) :=
    countedSquaresExist (treesIn input) (locationsOfOrdered (mapRows input) '#') strictlyRightFinds
  (squares, withSameTrees (memTreesIn input) exactly)

theorem gridAlignedSquaresExist ∀ (input: Text):
    ∃ (squares: Set (Set Location)) => ∀ (corners: Set Location) => corners ∈ squares
      ↔ (IsGridAligned corners ∧ AllTrees (TreeAt input) corners) :=
  let (squares, exactly) := countedSquaresExist (treesIn input) (locationsOfOrdered (mapRows input) '#') levelFinds
  (squares, withSameTrees (memTreesIn input) exactly)
