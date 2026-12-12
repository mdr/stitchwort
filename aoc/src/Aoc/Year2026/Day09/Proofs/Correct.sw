--| Day 9's code against its spec (`Spec/Spec.sw`). Draft: the statements are settled for review, the
--| proofs are open (`?`).

namespace Aoc.Year2026.Day09.Proofs
import Aoc.Year2026.Day09 (..)
import Aoc.Year2026.Day09.Spec (..)
import Aoc.Common (Direction, Grid, Position)
import Std (Fail, Map, Nat, Option, Relation, Result, Text)

-- Layer 1: the shapes

theorem connectsMeans ∀ (shape: Shape) (direction: Direction):
    shape.connects direction = True ↔ Connects shape direction :=
  match shape with
    | Vertical | Horizontal | DownRight | DownLeft | UpRight | UpLeft =>
      { forward = held => cases, backward = held => cases }

theorem otherEndSome ∀ (shape: Shape) (arrivedFrom onward: Direction):
    shape.otherEnd arrivedFrom = Some onward
      ↔ Connects shape arrivedFrom ∧ Connects shape onward ∧ arrivedFrom ≠ onward :=
  match shape with
    | Vertical | Horizontal | DownRight | DownLeft | UpRight | UpLeft =>
      { forward = held => cases, backward = (onArrival, onOnward, apart) => cases }

theorem joiningConnects ∀ (from to: Direction) (shape: Shape)
    (joined: Shape.joining from to = Some shape):
    Connects shape from ∧ Connects shape to :=
  cases

--| For two different directions, the one shape that connects both.
theorem joiningMeans ∀ (from to: Direction) (shape: Shape)
    (different: from ≠ to):
    Shape.joining from to = Some shape ↔ Connects shape from ∧ Connects shape to :=
  match shape, from, to with
    | _, Up, Up => (different byComputing).impossible
    | _, Down, Down => (different byComputing).impossible
    | _, Left, Left => (different byComputing).impossible
    | _, Right, Right => (different byComputing).impossible
    | _, _, _ => { forward = held => cases, backward = (onFrom, onTo) => cases }

theorem printTimeMeans ∀ (shapes: Map Position Shape): totalPrintTime shapes = printTime shapes := byComputing

-- Parsing

--| The grid `parseBoard` reads is the sketch the input draws.
theorem parseSketched ∀ (input: Text) (grid: Grid Tile)
    (parsed: Fail.toResult (() => parseBoard input) = Ok grid):
    Sketches input grid :=
  ?

--| Input drawing a sketch is read as that grid.
theorem parseComplete ∀ (input: Text) (grid: Grid Tile)
    (sketched: Sketches input grid):
    Fail.toResult (() => parseBoard input) = Ok grid :=
  ?

-- Layer 2: part 1

--| A deduced shape is the shape in every valid repair: the local reasoning never rules out the
--| repair's own shapes.
theorem deducedInEveryRepair ∀ (grid: Grid Tile) (shapes: Map Position Shape) (position: Position) (shape: Shape)
    (valid: ValidRepair grid shapes)
    (deduced: Deduced grid position shape):
    shapes.get position = Some shape :=
  ?

--| An answer from part 1 is the print time of the deduced traces.
theorem part1Sound ∀ (grid: Grid Tile) (time: Nat)
    (solved: Fail.toResult (() => solvePart1 grid) = Ok time):
    Part1Answer grid time :=
  ?

--| Part 1 answers whenever the board can be repaired at all.
theorem part1Answers ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (valid: ValidRepair grid shapes):
    ∃ (time: Nat) => Fail.toResult (() => solvePart1 grid) = Ok time :=
  ?

-- Layer 3: the loop check

--| `isSingleLoop` accepts exactly the joined traces, at least one, that form one connected circuit.
theorem isSingleLoopMeans ∀ (shapes: Map Position Shape):
    isSingleLoop shapes = True
      ↔ Joined shapes
        ∧ (∃ (position: Position) => position ∈ shapes)
        ∧ ∀ (a b: Position) => a ∈ shapes → b ∈ shapes → Relation.Reaches (Linked shapes) a b :=
  ?

-- Layer 4: part 2

--| An answer from part 2 is the print time of the board's only single-loop repair.
theorem part2Sound ∀ (grid: Grid Tile) (time: Nat)
    (solved: Fail.toResult (() => solvePart2 grid) = Ok time):
    Part2Answer grid time :=
  ?

--| Part 2 answers whenever the board has exactly one single-loop repair.
theorem part2Answers ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (only: ∀ (other: Map Position Shape) => SingleLoop grid other → other = shapes):
    Fail.toResult (() => solvePart2 grid) = Ok (printTime shapes) :=
  ?

-- From the input text

--| An answer part 1 gives for the input is the print time of the deduced traces of the board it
--| sketches.
theorem part1SoundFromInput ∀ (input: Text) (time: Nat)
    (solved: Fail.toResult (() => parseBoard input |> solvePart1) = Ok time):
    ∃ (grid: Grid Tile) => Sketches input grid ∧ Part1Answer grid time :=
  Fail.thenEqOk [t := () => parseBoard input] [k := solvePart1] solved (grid parsed answered =>
    (grid, parseSketched input grid parsed, part1Sound grid time answered))

--| Part 1 answers for any input sketching a board that can be repaired.
theorem part1AnswersFromInput ∀ (input: Text) (grid: Grid Tile) (shapes: Map Position Shape)
    (sketched: Sketches input grid)
    (valid: ValidRepair grid shapes):
    ∃ (time: Nat) => Fail.toResult (() => parseBoard input |> solvePart1) = Ok time :=
  rewrite Fail.toResultThen (() => parseBoard input) solvePart1, parseComplete input grid sketched then
    part1Answers grid shapes valid

--| An answer part 2 gives for the input is the print time of the only single-loop repair of the board
--| it sketches.
theorem part2SoundFromInput ∀ (input: Text) (time: Nat)
    (solved: Fail.toResult (() => parseBoard input |> solvePart2) = Ok time):
    ∃ (grid: Grid Tile) => Sketches input grid ∧ Part2Answer grid time :=
  Fail.thenEqOk [t := () => parseBoard input] [k := solvePart2] solved (grid parsed answered =>
    (grid, parseSketched input grid parsed, part2Sound grid time answered))

--| Part 2 answers for any input sketching a board with exactly one single-loop repair.
theorem part2AnswersFromInput ∀ (input: Text) (grid: Grid Tile) (shapes: Map Position Shape)
    (sketched: Sketches input grid)
    (loop: SingleLoop grid shapes)
    (only: ∀ (other: Map Position Shape) => SingleLoop grid other → other = shapes):
    Fail.toResult (() => parseBoard input |> solvePart2) = Ok (printTime shapes) :=
  rewrite Fail.toResultThen (() => parseBoard input) solvePart2, parseComplete input grid sketched then
    part2Answers grid shapes loop only
