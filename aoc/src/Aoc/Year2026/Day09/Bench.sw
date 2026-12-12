--| The solver's benchmark on day 9's input (`task bench:solver`): part 1 (`deduce` alone), part 2
--| (`deduce`, then `solutions` on every pocket), and a search for the whole loop in reading order
--| with a propagator that rules out loops closing early. Each entry reads the input on stdin.

namespace Aoc.Year2026.Day09.Bench
import Aoc.Year2026.Day09 (Board, Shape, isSingleLoop, parseBoard, solvePart1, solvePart2, totalPrintTime)
import Aoc.Common (
  Branching,
  Completeness,
  Constraint,
  ConstraintProblem,
  Direction,
  Narrow,
  Position,
  Propagator,
  Pruning,
  Store,
  Wake
)
import Std (Fail, IO, List, Nat, Option, Set)

def part1(): {IO, Fail} () := IO.print "Part 1: ${IO.readAll() |> parseBoard |> solvePart1}"

def part2(): {IO, Fail} () := IO.print "Part 2: ${IO.readAll() |> parseBoard |> solvePart2}"

def joining (from to: Direction): Option Shape := Shape.all.find (shape => shape.connects from && shape.connects to)

type ChainWalk =
  | Closed (length: Nat)
  | EndsAt (last: Position) (towards: Direction) (length: Nat) (visited: List Position)

def ChainWalk.extend (walk: ChainWalk) (through: Position): ChainWalk := match walk with
  | Closed length => Closed (length + 1)
  | EndsAt last towards length visited => EndsAt last towards (length + 1) [through, ..visited]

def walkChain (store: Store Position Shape) (start at: Position) (leaving: Direction) (fuel: Nat): ChainWalk :=
  match fuel with
    | Zero => EndsAt at leaving 0 []
    | Succ rest =>
      let connectedNext: Option (Position, Shape) :=
        (let next <- at.step leaving;
         let shape <- store.value next; if shape.connects leaving.opposite then Some (next, shape) else None)
      match connectedNext with
        | None => EndsAt at leaving 0 []
        | Some (next, shape) =>
          if next == start then Closed 1
          else
            match shape.otherEnd leaving.opposite with
              | None => EndsAt at leaving 0 []
              | Some onward => walkChain store start next onward rest |> .extend next

def closeEarly (total: Nat) (store: Store Position Shape) (tile: Position): List (Pruning Position Shape) :=
  match store.value tile with
    | None => []
    | Some shape =>
      match shape.ends.toList with
        | [one, other] =>
          match walkChain store tile tile one total, walkChain store tile tile other total with
            | Closed length, _ => if length == total then [] else [Keep tile Set.empty]
            | EndsAt first firstTowards firstLength _, EndsAt last lastTowards lastLength _ =>
              let gap: Option (Pruning Position Shape) :=
                (let firstGap <- first.step firstTowards;
                 let lastGap <- last.step lastTowards;
                 let closing <- joining firstTowards.opposite lastTowards.opposite;
                 if firstGap == lastGap && firstLength + lastLength + 2 < total then
                   Some (Remove firstGap (Set.singleton closing))
                 else None)
              gap.toList
            | EndsAt _ _ _ _, Closed _ => []
        | _ => []

def chainTiles (store: Store Position Shape) (total: Nat) (tile: Position): List Position := match store.value tile with
  | None => []
  | Some shape => shape.ends.toList.flatMap (direction =>
    match walkChain store tile tile direction total with
      | EndsAt _ _ _ visited => visited
      | Closed _ => [])

def visit (store: Store Position Shape) (total: Nat)
    (checked: (Set Position, List (Pruning Position Shape))) (tile: Position):
    (Set Position, List (Pruning Position Shape)) :=
  let (seen, prunings) := checked
  if tile ∈ seen then checked
  else (seen ∪ [tile, ..chainTiles store total tile].toSet, closeEarly total store tile ++ prunings)

def noEarlyLoop (total: Nat): Propagator Position Shape := {
  wake = WhenSettled,
  narrow = OfChanged (store changed => changed.toList.foldLeft (Set.empty, []) (visit store total) |> Pair.snd)
}

--| The board as one search problem: every tile's shape, and a single loop through them all.
def loopProblem (board: Board): ConstraintProblem Position Shape :=
  let problem := board.asConstraintProblem
  let total := problem.variables.size
  let singleLoop: Constraint Position Shape :=
    { scope = problem.variables.toList, holds = isSingleLoop, propagators = [noEarlyLoop total] }
  { problem | constraints = [..problem.constraints, singleLoop] }

def readingOrder(): {IO, Fail} () :=
  let problem := IO.readAll() |> parseBoard |> Board.ofGrid |> loopProblem
  match problem.solutionsUpTo 1 (branchOn := InOrder problem.variables.toList) with
    | Complete [shapes, .._] => IO.print "Reading order: ${totalPrintTime shapes}"
    | _ => IO.print "Reading order: nothing found"
