namespace Aoc.Scratch.SolverNat
import Std (Fail, IO, List, Map, Nat, Option, Set, Text)
import Aoc.Common (Constraint, ConstraintProblem, Direction, Inference, Position, Propagator, Values)
import Aoc.Year2026.Day09 (Board, Shape, makeConnectivityConstraint)

-- Day 9 part 1 with each variable numbered row * width + column instead of a Position.

def Board.index (board: Board) (position: Position): Nat := position.row * board.grid.width + position.column

def Board.position (board: Board) (index: Nat): Position :=
  { row = index / board.grid.width, column = index % board.grid.width }

def Board.asNatProblem (board: Board): ConstraintProblem Nat Shape :=
  let positions := board.grid.positionsWhere (.isUnobstructed)
  let candidateShapes := positions.map (position => (board.index position, board.getCandidateShapes position)) |> .toMap
  {
    variables = positions.map board.index,
    values = index => Among (candidateShapes.get index |> .getOrElse Set.empty),
    constraints = positions.flatMap (position =>
      board.links position
        |> .map (link =>
          match link.scope with
            | [first, second] =>
              let direction := if second.row == first.row then Right else Down
              Constraint.link
                (board.index first)
                (board.index second)
                (mine theirs => mine.connects direction == theirs.connects direction.opposite)
                [Propagator.full]
            | _ => Constraint.link 0 0 (_ _ => False) []))
  }

def solvePart1 (board: Board): {Fail} Nat := match board.asNatProblem.deduce with
  | Deduced known => known.toList.foldLeft 0 (total (index, shape) =>
    let position := board.position index
    total + shape.printTime * (1 + position.row + 1000 * position.column))
  | Conflict _ _ => Fail.fail "conflict"

def runPart1(): {IO, Fail} () :=
  let board := IO.readAll() |> Board.parse
  IO.print "Part 1: ${solvePart1 board}"
