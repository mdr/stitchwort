namespace Aoc.Year2026.Day09
import Std (Fail, IO, List, Map, Nat, Option, Set, Text)
import Aoc.Common (
  Completeness,
  Constraint,
  Direction,
  Grid,
  Inference,
  Position,
  ConstraintProblem,
  Propagator,
  Uniqueness,
  Values,
  parseGridWith
)

def main(): {IO, Fail} () :=
  let board := IO.readAll() |> Board.parse
  IO.print "Part 1: ${solvePart1 board}"
  IO.print "Part 2: ${solvePart2 board}"

type Shape = | Vertical | Horizontal | DownRight | DownLeft | UpRight | UpLeft

def Shape.all: Set Shape := [Vertical, Horizontal, DownRight, DownLeft, UpRight, UpLeft].toSet

def Shape.ends (shape: Shape): List Direction := match shape with
  | Vertical => [Up, Down]
  | Horizontal => [Left, Right]
  | DownRight => [Down, Right]
  | DownLeft => [Down, Left]
  | UpRight => [Up, Right]
  | UpLeft => [Up, Left]

def Shape.connects (shape: Shape) (direction: Direction): Bool := direction ∈ shape.ends

def Shape.printTime (shape: Shape): Nat := match shape with
  | Vertical => 2
  | Horizontal => 3
  | DownRight => 5
  | DownLeft => 7
  | UpRight => 11
  | UpLeft => 13

type Tile = | Obstruction | Damaged | Trace (shape: Shape)

def Tile.isUnobstructed (tile: Tile): Bool := match tile with
  | Obstruction => False
  | Damaged | Trace _ => True

type Board = { grid: Grid Tile }

def Board.parse (input: Text): {Fail} Board := {
  grid = input
    |> parseGridWith [
      ('#', Obstruction),
      ('.', Damaged),
      ('|', Trace Vertical),
      ('-', Trace Horizontal),
      ('F', Trace DownRight),
      ('7', Trace DownLeft),
      ('L', Trace UpRight),
      ('J', Trace UpLeft)
    ]
}

def Board.isUnobstructed (board: Board) (position: Position): Bool := board.grid.at position |> .any (.isUnobstructed)

def Board.findUnobstructedNeighbour (board: Board) (position: Position) (direction: Direction): Option Position :=
  board.grid.step position direction |> .filter board.isUnobstructed

def Board.getCandidateShapes (board: Board) (position: Position): Set Shape := match board.grid.at position with
  | Some (Trace shape) => Set.singleton shape
  | _ =>
    def shapeFitsHere (shape: Shape): Bool :=
      shape.ends.all (direction => (board.findUnobstructedNeighbour position direction).isSome)
    Shape.all.filter shapeFitsHere

def makeConnectivityConstraint (from to: Position) (direction: Direction): Constraint Position Shape :=
  def connectionsMatch (mine theirs: Shape): Bool := mine.connects direction == theirs.connects direction.opposite
  Constraint.link from to connectionsMatch [Propagator.full]

def Board.links (board: Board) (position: Position): List (Constraint Position Shape) :=
  [Right, Down].filterMap (direction =>
    board.findUnobstructedNeighbour position direction
      |> .map (neighbour => makeConnectivityConstraint position neighbour direction))

def Board.asConstraintProblem (board: Board): ConstraintProblem Position Shape :=
  let unobstructedPositions := board.grid.positionsWhere (.isUnobstructed)
  {
    variables = unobstructedPositions,
    values = position => Among (board.getCandidateShapes position),
    constraints = unobstructedPositions.flatMap board.links
  }

def stepsAround (shapes: Map Position Shape) (start at: Position) (leaving: Direction) (fuel: Nat): Option Nat :=
  match fuel with
    | Zero => None
    | Succ rest =>
      let next <- at.step leaving
      if next == start then Some 1
      else
        let shape <- shapes.get next
        let onward <- shape.ends.filter (!= leaving.opposite) |> .only
        let steps <- stepsAround shapes start next onward rest
        Some (steps + 1)

def isSingleLoop (shapes: Map Position Shape): Bool := match shapes.min with
  | None => False
  | Some (start, shape) =>
    match shape.ends with
      | [leaving, .._] => stepsAround shapes start start leaving shapes.size == Some shapes.size
      | [] => False

def Board.asLoopProblem (board: Board): ConstraintProblem Position Shape :=
  let problem := board.asConstraintProblem
  let singleLoop: Constraint Position Shape := { scope = problem.variables, holds = isSingleLoop, propagators = [] }
  { problem | constraints = [..problem.constraints, singleLoop] }

def positionFactor (position: Position): Nat := 1 + position.row + 1000 * position.column

def totalPrintTime (shapes: Map Position Shape): Nat :=
  shapes.sumBy (position shape => shape.printTime * positionFactor position)

def solvePart1 (board: Board): {Fail} Nat := match board.asConstraintProblem.deduce with
  | Deduced known => totalPrintTime known
  | Conflict position _ => Fail.fail "no shape fits row ${position.row + 1}, column ${position.column + 1}"

def solvePart2 (board: Board): {Fail} Nat := match board.asLoopProblem.only with
  | Complete (OneSolution shapes) => totalPrintTime shapes
  | Complete NoSolution => Fail.fail "no repair makes a single loop"
  | Complete (SeveralSolutions _ _) => Fail.fail "more than one repair makes a single loop"
  | Unbounded _ _ => Fail.fail "some tile has no shapes to try"
