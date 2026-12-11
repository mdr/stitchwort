namespace Aoc.Scratch.SolverArr
import Std (Array, Fail, IO, List, Map, Nat, Option, Result, Set, Text)
import Aoc.Common (Direction, Position, Values)
import Aoc.Year2026.Day09 (Board, Shape, Tile)

-- Day 9 part 1 on the array prototype, the unobstructed positions numbered row by row.

def Board.asArrayProblem (board: Board): (Array Position, Problem Shape) :=
  let positions := board.grid.positionsWhere (.isUnobstructed)
  let numbers := positions.withIndex.map ((index, position) => (position, index)) |> .toMap
  let candidateShapes := positions.map board.getCandidateShapes |> .toArray
  def link (numbers: Map Position Nat) (position: Position) (direction: Direction): Option (Constraint Shape) :=
    let neighbour <- board.findUnobstructedNeighbour position direction
    let first <- numbers.get position
    let second <- numbers.get neighbour
    Some
      (Constraint.link first second
        (mine theirs => mine.connects direction == theirs.connects direction.opposite)
        [Propagator.full])
  (
    positions.toArray,
    {
      count = positions.length,
      values = index => Among (candidateShapes.getOr index Set.empty),
      constraints = positions.flatMap (position => [Right, Down].filterMap (link numbers position))
    }
  )

def solvePart1 (board: Board): {Fail} Nat :=
  let (positions, problem) := board.asArrayProblem
  match problem.deduce with
    | Ok known => known.toList.foldLeft 0 (total (index, shape) =>
      match positions.get index with
        | Some position => total + shape.printTime * (1 + position.row + 1000 * position.column)
        | None => total)
    | Err _ => Fail.fail "conflict"

def runPart1(): {IO, Fail} () :=
  let board := IO.readAll() |> Board.parse
  IO.print "Part 1: ${solvePart1 board}"

def runParse(): {IO, Fail} () :=
  let board := IO.readAll() |> Board.parse
  IO.print "width ${board.grid.width}"

def runSetup(): {IO, Fail} () :=
  let board := IO.readAll() |> Board.parse
  let (positions, problem) := board.asArrayProblem
  let network := problem.network
  IO.print
    "variables ${problem.count}, constraints ${problem.constraints.length}, size ${problem.store.size}, propagators ${network.propagators.size}"

-- The same problem, with the grid's rows read into arrays once, so a cell is found in O(1)
-- (`Grid.at` walks the lists, and `Grid.contains` measures the first row, on every call).
type Tiles = { rows: Array (Array Tile), width: Nat }

def Tiles.at (tiles: Tiles) (row column: Nat): Option Tile := tiles.rows.get row |> .flatMap (.get column)

def Tiles.step (tiles: Tiles) (position: Position) (direction: Direction): Option Position :=
  position.step direction |> .filter (next => tiles.at next.row next.column |> .any (.isUnobstructed))

def Tiles.shapesAt (tiles: Tiles) (position: Position): Set Shape := match tiles.at position.row position.column with
  | Some (Trace shape) => Set.singleton shape
  | _ => Shape.all.filter (shape => shape.ends.all (direction => (tiles.step position direction).isSome))

def Tiles.link (tiles: Tiles) (numbers: Map Position Nat) (position: Position) (direction: Direction):
    Option (Constraint Shape) :=
  let neighbour <- tiles.step position direction
  let first <- numbers.get position
  let second <- numbers.get neighbour
  Some
    (Constraint.link first second
      (mine theirs => mine.connects direction == theirs.connects direction.opposite)
      [Propagator.full])

def Board.asArrayProblemFast (board: Board): (Array Position, Problem Shape) :=
  let tiles: Tiles := { rows = board.grid.rows.map (.toArray) |> .toArray, width = board.grid.width }
  let positions := board.grid.positionsWhere (.isUnobstructed)
  let numbers := positions.withIndex.map ((index, position) => (position, index)) |> .toMap
  let candidateShapes := positions.map tiles.shapesAt |> .toArray
  (
    positions.toArray,
    {
      count = positions.length,
      values = index => Among (candidateShapes.getOr index Set.empty),
      constraints = positions.flatMap (position => [Right, Down].filterMap (tiles.link numbers position))
    }
  )

def runPart1Fast(): {IO, Fail} () :=
  let board := IO.readAll() |> Board.parse
  let (positions, problem) := board.asArrayProblemFast
  match problem.deduce with
    | Ok known =>
      let total := known.toList.foldLeft 0 (total (index, shape) =>
        match positions.get index with
          | Some position => total + shape.printTime * (1 + position.row + 1000 * position.column)
          | None => total)
      IO.print "Part 1: ${total}"
    | Err _ => Fail.fail "conflict"
