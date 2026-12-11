namespace Aoc.Year2026.Day09
import Std (Fail, IO, List, Nat, Set, Text)
import Aoc.Common (
  Constraint,
  Direction,
  Grid,
  Inference,
  Position,
  ConstraintProblem,
  Propagator,
  Values,
  parseGridWith
)

def main(): {IO, Fail} () :=
  let board := IO.readAll() |> Board.parse
  IO.print "Part 1: ${solvePart1 board}"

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

def positionFactor (position: Position): Nat := 1 + position.row + 1000 * position.column

def solvePart1 (board: Board): {Fail} Nat := match board.asConstraintProblem.deduce with
  | Deduced known => known.sumBy (position shape => shape.printTime * positionFactor position)
  | Conflict position _ => Fail.fail "no shape fits row ${position.row + 1}, column ${position.column + 1}"
