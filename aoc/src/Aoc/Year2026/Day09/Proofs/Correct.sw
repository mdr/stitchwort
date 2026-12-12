--| Day 9's code against its spec (`Spec/Spec.sw`). Draft: the statements are settled for review, the
--| proofs are open (`?`).

namespace Aoc.Year2026.Day09.Proofs
import Aoc.Year2026.Day09 (..)
import Aoc.Year2026.Day09.Spec (..)
import Aoc.Year2026.Day09.Proofs.Parse (parseComplete, parseSketched)
import Aoc.Common (Direction, Grid, Position)
import Std (DecEq, Eq, Fail, Map, Nat, Option, Relation, Result, Set, Text)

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

-- Layer 2: part 1

--| What a repair leaves possible at each tile: its own shape there, if it has one.
def repairPossible (shapes: Map Position Shape) (position: Position): Set Shape :=
  Shape.all.filter (shape => shapes.get position == Some shape)

theorem inShapeAll ∀ (shape: Shape): shape ∈ Shape.all := cases

theorem repairPossibleGet ∀ (shapes: Map Position Shape) (position: Position) (shape: Shape)
    (member: shape ∈ repairPossible shapes position):
    shapes.get position = Some shape :=
  DecEq.sound
    ((Set.containsFilterIff Shape.all shape (shape => shapes.get position == Some shape)).forward member).right

theorem getRepairPossible ∀ (shapes: Map Position Shape) (position: Position) (shape: Shape)
    (found: shapes.get position = Some shape):
    shape ∈ repairPossible shapes position :=
  (Set.containsFilterIff Shape.all shape (shape => shapes.get position == Some shape)).backward
    (Both (inShapeAll shape) (rewrite found then DecEq.refl (Some shape)))

--| Towards each direction, a repaired trace either agrees with the repair's shape next door, or
--| connects nowhere where no trace is.
theorem repairSide ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (covers: ∀ (position: Position) => position ∈ shapes ↔ HoldsTrace grid position)
    (joined: Joined shapes)
    (position: Position) (shape: Shape) (direction: Direction)
    (found: shapes.get position = Some shape):
    (∃ (neighbour: Position) (other: Shape) => position.step direction = Some neighbour
      ∧ other ∈ repairPossible shapes neighbour
      ∧ Agrees shape other direction)
      ∨ (¬Connects shape direction
        ∧ ∀ (neighbour: Position) => position.step direction = Some neighbour → ¬HoldsTrace grid neighbour) :=
  let towards := joined position shape direction found
  match stepped: position.step direction with
    | None => Inr (
      connects =>
        match towards.forward connects with
          | Witness neighbour (Witness other (Both step rest)) => cases,
      neighbour step holds => cases
    )
    | Some neighbour =>
      match there: shapes.get neighbour with
        | Some other => Inl (
          neighbour,
          other,
          byComputing,
          getRepairPossible shapes neighbour other there,
          {
            forward = connects =>
              match towards.forward connects with
                | Witness found2 (Witness other2 (Both step2 (Both get2 back))) =>
                  let same := Option.someInjective step2
                  let sameShape: other = other2 :=
                    Option.someInjective (Eq.trans there.flipped (rewrite same then get2))
                  rewrite sameShape then back,
            backward = back => towards.backward (neighbour, other, stepped, there, back)
          }
        )
        | None => Inr (
          connects =>
            match towards.forward connects with
              | Witness found2 (Witness other2 (Both step2 (Both get2 back))) =>
                let same := Option.someInjective step2
                let clash: shapes.get neighbour = Some other2 := rewrite same then get2
                rewrite there at clash then cases,
          neighbour2 step2 holds =>
            let member := (covers neighbour2).backward holds
            let same := Option.someInjective step2
            rewrite <- same, there at member then cases
        )

--| A valid repair's own shapes are never ruled out.
theorem repairSupported ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (covers: ∀ (position: Position) => position ∈ shapes ↔ HoldsTrace grid position)
    (keeps: ∀ (position: Position) (shape: Shape) => grid.at position = Some (Trace shape)
      → shapes.get position = Some shape)
    (joined: Joined shapes):
    Supported grid (repairPossible shapes) :=
  position shape member =>
    let found := repairPossibleGet shapes position shape member
    (
      (covers position).forward (Map.containsOfGet shapes position shape found),
      kept given => Option.someInjective (Eq.trans found.flipped (keeps position kept given)),
      direction => repairSide grid shapes covers joined position shape direction found
    )

--| A deduced shape is the shape in every valid repair: the local reasoning never rules out the
--| repair's own shapes.
theorem deducedInEveryRepair ∀ (grid: Grid Tile) (shapes: Map Position Shape) (position: Position) (shape: Shape)
    (valid: ValidRepair grid shapes)
    (deduced: Deduced grid position shape):
    shapes.get position = Some shape :=
  match valid with
    | (Both covers keeps, joined) =>
      match deduced with
        | (Witness possible (Both supported member), only) =>
          let holds := (supported position shape member).left
          match Map.getOfContains shapes position ((covers position).backward holds) with
            | Witness own found =>
              let ownPossible: Possible grid position own := (
                repairPossible shapes,
                repairSupported grid shapes covers keeps joined,
                getRepairPossible shapes position own found
              )
              rewrite <- only own ownPossible then found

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
