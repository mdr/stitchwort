--| Day 9 as the puzzle states it. Each tile of the mainboard is an obstruction, a damaged trace or
--| a trace of one of six shapes, and traces "always seem to connect in exactly two directions". Part
--| 1 deduces the shapes of as many damaged traces as it can; part 2 repairs every damaged trace so
--| that all the traces form "a single giant closed loop". Either answer is the total print time of
--| the traces known.

namespace Aoc.Year2026.Day09.Spec
import Aoc.Year2026.Day09 (Board, Shape, Tile)
import Aoc.Common (Direction, Position)
import Std (Map, Nat, Option, Relation, Set)

--| "| is a vertical trace. It connects to the tiles above and below it", and so on for each shape.
def Connects (shape: Shape) (direction: Direction): Prop := match shape with
  | Vertical => direction = Up ∨ direction = Down
  | Horizontal => direction = Left ∨ direction = Right
  | DownRight => direction = Down ∨ direction = Right
  | DownLeft => direction = Down ∨ direction = Left
  | UpRight => direction = Up ∨ direction = Right
  | UpLeft => direction = Up ∨ direction = Left

--| "Every tile on this side of the mainboard is supposed to be either an obstruction or a trace":
--| the tiles that hold a trace, damaged or not.
def HoldsTrace (board: Board) (position: Position): Prop :=
  board.grid.at position = Some Damaged ∨ ∃ (shape: Shape) => board.grid.at position = Some (Trace shape)

--| A repair: a trace on exactly the tiles that hold one, each undamaged trace keeping its shape.
def Repair (board: Board) (shapes: Map Position Shape): Prop :=
  (∀ (position: Position) => position ∈ shapes ↔ HoldsTrace board position)
    ∧ ∀ (position: Position) (shape: Shape) => board.grid.at position = Some (Trace shape)
      → shapes.get position = Some shape

--| Towards `direction`, the trace at `position` meets a trace that connects back to it.
def MeetsTowards (shapes: Map Position Shape) (position: Position) (direction: Direction): Prop :=
  ∃ (neighbour: Position) (other: Shape) => position.step direction = Some neighbour
    ∧ shapes.get neighbour = Some other
    ∧ Connects other direction.opposite

--| "Traces always seem to connect in exactly two directions": every trace connects exactly towards
--| the neighbours that connect back to it. Each shape has two ends, so each trace meets exactly two.
def Joined (shapes: Map Position Shape): Prop :=
  ∀ (position: Position) (shape: Shape) (direction: Direction) => shapes.get position = Some shape
    → (Connects shape direction ↔ MeetsTowards shapes position direction)

--| A repair that the puzzle accepts as a mainboard: every trace joined to its neighbours.
def ValidRepair (board: Board) (shapes: Map Position Shape): Prop := Repair board shapes ∧ Joined shapes

-- Part 1

--| Two shapes on neighbouring tiles agree when the first connects towards the second exactly when
--| the second connects back.
def Agrees (shape other: Shape) (direction: Direction): Prop :=
  Connects shape direction ↔ Connects other direction.opposite

--| Shapes `possible` leaves at each tile, none of them ruled out by the puzzle's reasoning: an
--| undamaged trace keeps its shape, and towards each direction a shape either agrees with some shape
--| still possible next door, or connects nowhere where no trace can be ("there is no trace above it
--| or to its left", "nor can it connect to an obstruction").
def Supported (board: Board) (possible: Position → Set Shape): Prop :=
  ∀ (position: Position) (shape ∈ possible position) => HoldsTrace board position
    ∧ (∀ (kept: Shape) => board.grid.at position = Some (Trace kept) → shape = kept)
    ∧ ∀ (direction: Direction) => (∃ (neighbour: Position) (other: Shape) => position.step direction = Some neighbour
      ∧ other ∈ possible neighbour
      ∧ Agrees shape other direction)
      ∨ (¬Connects shape direction
        ∧ ∀ (neighbour: Position) => position.step direction = Some neighbour → ¬HoldsTrace board neighbour)

--| A shape the reasoning never rules out at this tile.
def Possible (board: Board) (position: Position) (shape: Shape): Prop :=
  ∃ (possible: Position → Set Shape) => Supported board possible ∧ shape ∈ possible position

--| "A few damaged traces ... could only possibly be a single shape. ... Continuing in this way,
--| deduce the shape of as many of the damaged traces as you can": the tile's only possible shape.
--| This is the puzzle's local reasoning, neighbour by neighbour, not "the shape every valid repair
--| gives the tile", which can force more.
def Deduced (board: Board) (position: Position) (shape: Shape): Prop :=
  Possible board position shape ∧ ∀ (other: Shape) => Possible board position other → other = shape

-- Print time

--| "| takes 2 microseconds to print", and so on.
def basePrintTime (shape: Shape): Nat := match shape with
  | Vertical => 2
  | Horizontal => 3
  | DownRight => 5
  | DownLeft => 7
  | UpRight => 11
  | UpLeft => 13

--| "The position factor starts at 1; it goes up by 1 for each tile between this tile and the top edge
--| of the board, and it goes up by 1000 for each tile between this tile and the left edge."
def positionFactor (position: Position): Nat := 1 + position.row + 1000 * position.column

--| The total print time of the traces in `shapes`.
def printTime (shapes: Map Position Shape): Nat :=
  shapes.sumBy (position shape => basePrintTime shape * positionFactor position)

--| Part 1's answer: the print time of every undamaged trace and every deduced damaged one.
def Part1Answer (board: Board) (time: Nat): Prop :=
  ∃ (known: Map Position Shape) => (∀ (position: Position) (shape: Shape) => known.get position = Some shape
    ↔ Deduced board position shape)
    ∧ printTime known = time

-- Part 2

--| Neighbouring traces that connect to each other.
def Linked (shapes: Map Position Shape) (position other: Position): Prop :=
  ∃ (direction: Direction) (shape: Shape) => position.step direction = Some other
    ∧ shapes.get position = Some shape
    ∧ Connects shape direction
    ∧ MeetsTowards shapes position direction

--| "Every trace on the board forms a single connected circuit": a valid repair with at least one trace,
--| in which every trace can be reached from every other along linked traces. Every trace meets exactly
--| two others, so the circuit is one closed loop.
def SingleLoop (board: Board) (shapes: Map Position Shape): Prop :=
  ValidRepair board shapes
    ∧ (∃ (position: Position) => position ∈ shapes)
    ∧ ∀ (a b: Position) => a ∈ shapes → b ∈ shapes → Relation.Reaches (Linked shapes) a b

--| Part 2's answer: the print time of the board repaired as a single loop, the only such repair.
def Part2Answer (board: Board) (time: Nat): Prop :=
  ∃ (shapes: Map Position Shape) => SingleLoop board shapes
    ∧ printTime shapes = time
    ∧ ∀ (other: Map Position Shape) => SingleLoop board other → other = shapes
