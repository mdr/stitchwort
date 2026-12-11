namespace Aoc.Scratch.SolverArr2
import Std (Array, Fail, IO, List, Map, Nat, Option, Result, Set, Text)
import Aoc.Common (Direction, Position, Pruning, Values, Wake)
import Aoc.Year2026.Day09 (Board, Shape, Tile, isSingleLoop, totalPrintTime)
import Aoc.Scratch.SolverArr (Tiles)
import Spike09 (ChainWalk, Closed, EndsAt)

def joining (from to: Direction): Option Shape := Shape.all.toList.find (shape => from ∈ shape.ends && to ∈ shape.ends)

-- Spike09's reading-order search on the array prototype: variable `row * width + column`.

type Layout = { height: Nat, width: Nat }

def Layout.index (layout: Layout) (position: Position): Option Nat :=
  if position.row < layout.height && position.column < layout.width then
    Some (position.row * layout.width + position.column)
  else None

def Layout.position (layout: Layout) (index: Nat): Position :=
  { row = index / layout.width, column = index % layout.width }

def Layout.value (layout: Layout) (store: Store Shape) (position: Position): Option Shape :=
  layout.index position |> .flatMap store.value

def walkChain (layout: Layout) (store: Store Shape) (start at: Position) (leaving: Direction) (fuel: Nat): ChainWalk :=
  match fuel with
    | Zero => EndsAt at leaving 0 []
    | Succ rest =>
      let connectedNext: Option (Position, Shape) :=
        (let next <- at.step leaving;
         let shape <- layout.value store next; if leaving.opposite ∈ shape.ends then Some (next, shape) else None)
      match connectedNext with
        | None => EndsAt at leaving 0 []
        | Some (next, shape) =>
          if next == start then Closed 1
          else
            match shape.ends.filter (!= leaving.opposite) |> .only with
              | None => EndsAt at leaving 0 []
              | Some onward => walkChain layout store start next onward rest |> .extend next

def gapPruning (layout: Layout) (total: Nat) (first: Position) (firstTowards: Direction) (firstLength: Nat)
    (last: Position) (lastTowards: Direction) (lastLength: Nat):
    Option (Pruning Nat Shape) :=
  let firstGap <- first.step firstTowards
  let lastGap <- last.step lastTowards
  let closing <- joining firstTowards.opposite lastTowards.opposite
  let gapIndex <- layout.index firstGap
  if firstGap == lastGap && firstLength + lastLength + 2 < total then Some (Remove gapIndex (Set.singleton closing))
  else None

def closeEarly (layout: Layout) (total: Nat) (store: Store Shape) (index: Nat): List (Pruning Nat Shape) :=
  let tile := layout.position index
  match store.value index with
    | None => []
    | Some shape =>
      match shape.ends with
        | [one, other] =>
          match walkChain layout store tile tile one total, walkChain layout store tile tile other total with
            | Closed length, _ => if length == total then [] else [Keep index Set.empty]
            | EndsAt first firstTowards firstLength _, EndsAt last lastTowards lastLength _ =>
              (gapPruning layout total first firstTowards firstLength last lastTowards lastLength).toList
            | EndsAt _ _ _ _, Closed _ => []
        | _ => []

def chainTiles (layout: Layout) (store: Store Shape) (total index: Nat): List Nat := match store.value index with
  | None => []
  | Some shape =>
    let tile := layout.position index
    shape.ends.flatMap (direction =>
      match walkChain layout store tile tile direction total with
        | EndsAt _ _ _ visited => visited.filterMap layout.index
        | Closed _ => [])

def visitTile (layout: Layout) (store: Store Shape) (total: Nat)
    (checked: (Set Nat, List (Pruning Nat Shape))) (tile: Nat):
    (Set Nat, List (Pruning Nat Shape)) :=
  let (seen, prunings) := checked
  if tile ∈ seen then checked
  else (seen ∪ [tile, ..chainTiles layout store total tile].toSet, closeEarly layout total store tile ++ prunings)

def noEarlyLoop (layout: Layout) (total: Nat): Propagator Shape := {
  wake = WhenSettled,
  narrow = store changed => changed.toList.foldLeft (Set.empty, []) (visitTile layout store total) |> Pair.snd
}

def Layout.shapes (layout: Layout) (store: Store Shape) (variables: List Nat): Map Position Shape :=
  variables.filterMap (index => store.value index |> .map (shape => (layout.position index, shape))) |> .toMap

def Board.loopProblem (board: Board): (Layout, List Nat, Problem Shape) :=
  let tiles: Tiles := { rows = board.grid.rows.map (.toArray) |> .toArray, width = board.grid.width }
  let layout: Layout := { height = board.grid.height, width = board.grid.width }
  let positions := board.grid.positionsWhere (.isUnobstructed)
  let variables := positions.filterMap layout.index
  let shapes := Array.tabulate (layout.height * layout.width) (index =>
    let position := layout.position index
    if tiles.at position.row position.column |> .any (.isUnobstructed) then tiles.shapesAt position else Set.empty)
  def link (tiles: Tiles) (layout: Layout) (position: Position) (direction: Direction): Option (Constraint Shape) :=
    let neighbour <- tiles.step position direction
    let first <- layout.index position
    let second <- layout.index neighbour
    Some
      (Constraint.link first second
        (mine theirs => mine.connects direction == theirs.connects direction.opposite)
        [Propagator.full])
  let total := positions.length
  let singleLoop: Constraint Shape := {
    scope = variables,
    propagators = [noEarlyLoop layout total],
    holds = store => isSingleLoop (layout.shapes store variables)
  }
  (
    layout,
    variables,
    {
      count = layout.height * layout.width,
      values = index => Among (shapes.getOr index Set.empty),
      constraints = [..positions.flatMap (position => [Right, Down].filterMap (link tiles layout position)), singleLoop]
    }
  )

def searchInOrder (problem: Problem Shape) (network: Network Shape) (order: List Nat) (agenda: Agenda)
    (store: Store Shape) (fuel: Nat):
    Option (Store Shape) :=
  match fuel with
    | Zero => None
    | Succ rest =>
      match network.propagate agenda store 1000000000 with
        | Err _ => None
        | Ok narrowed =>
          let remaining := order.dropWhile (variable => ((narrowed.candidates variable).map (.size)).getOrElse 0 <= 1)
          match remaining with
            | [] => if problem.constraints.all (constraint => constraint.holds narrowed) then Some narrowed else None
            | [chosen, ..later] =>
              (narrowed.candidates chosen).getOrElse Set.empty
                |> .toList
                |> .findMap (value =>
                  let (child, _) <- narrowed.copyStore.apply (Keep chosen (Set.singleton value))
                  searchInOrder problem network later
                    (network.wake child { queue = Set.empty, changed = Map.empty } chosen)
                    child
                    rest)

def runReadingOrder(): {IO, Fail} () :=
  let board := IO.readAll() |> Board.parse
  let (layout, variables, problem) := board.loopProblem
  let network := problem.network
  match searchInOrder problem network variables network.everything problem.store (variables.length + 1) with
    | Some store => IO.print "reading order: ${totalPrintTime (layout.shapes store variables)}"
    | None => IO.print "reading order: nothing found"
