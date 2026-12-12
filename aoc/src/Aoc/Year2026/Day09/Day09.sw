namespace Aoc.Year2026.Day09
import Std (Fail, Graph, IO, List, Map, Nat, Option, Set, Text)
import Aoc.Common (
  Completeness,
  Constraint,
  Direction,
  Grid,
  Inference,
  Narrow,
  Position,
  ConstraintProblem,
  Propagator,
  Pruning,
  Store,
  Values,
  Wake,
  directions,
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

--| `tileAt` is `grid.at` through a table built once: the solver looks tiles up many times, and `grid.at`
--| walks the rows as lists.
type Board = { grid: Grid Tile, tileAt: Position → Option Tile }

def Board.parse (input: Text): {Fail} Board :=
  let grid :=
    input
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
  { grid, tileAt = grid.lookup }

def Board.isUnobstructed (board: Board) (position: Position): Bool := board.tileAt position |> .any (.isUnobstructed)

def Board.findUnobstructedNeighbour (board: Board) (position: Position) (direction: Direction): Option Position :=
  board.grid.step position direction |> .filter board.isUnobstructed

def Board.getCandidateShapes (board: Board) (position: Position): Set Shape := match board.tileAt position with
  | Some (Trace shape) => Set.singleton shape
  | _ =>
    def Shape.fitsHere (shape: Shape): Bool :=
      shape.ends.all (direction => (board.findUnobstructedNeighbour position direction).isSome)
    Shape.all.filter (.fitsHere)

def makeConnectivityConstraint (from to: Position) (direction: Direction): Constraint Position Shape :=
  def connectionsMatch (mine theirs: Shape): Bool := mine.connects direction == theirs.connects direction.opposite
  Constraint.link from to connectionsMatch [Propagator.full]

def Board.links (board: Board) (position: Position): List (Constraint Position Shape) :=
  [Right, Down].filterMap (direction =>
    board.findUnobstructedNeighbour position direction
      |> .map (neighbour => makeConnectivityConstraint position neighbour direction))

def Board.asConstraintProblem (board: Board): ConstraintProblem Position Shape :=
  let unobstructedPositions := board.grid.positionsWhere (.isUnobstructed)
  let candidateShapes := Map.fromKeys unobstructedPositions.toSet board.getCandidateShapes
  {
    variables = unobstructedPositions,
    values = position => Among (candidateShapes.get position |> .getOrElse Set.empty),
    constraints = unobstructedPositions.flatMap board.links,
    index = board.grid.index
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

def positionFactor (position: Position): Nat := 1 + position.row + 1000 * position.column

def totalPrintTime (shapes: Map Position Shape): Nat :=
  shapes.sumBy (position shape => shape.printTime * positionFactor position)

def Board.deduceShapes (board: Board): {Fail} Map Position Shape := match board.asConstraintProblem.deduce with
  | Deduced known => known
  | Conflict position _ => Fail.fail "no shape fits row ${position.row + 1}, column ${position.column + 1}"

def solvePart1 (board: Board): {Fail} Nat := board.deduceShapes |> totalPrintTime

def Shape.otherEnd (shape: Shape) (arrivedFrom: Direction): Option Direction :=
  shape.ends.filter (!= arrivedFrom) |> .only

type LooseEnd = { tile: Position, towards: Direction }

type ChainEnd = { tile: Position, towards: Direction, length: Nat }

def connectedNext (known: Map Position Shape) (at: Position) (leaving: Direction): Option (Position, Shape) :=
  let next <- at.step leaving
  let shape <- known.get next
  if leaving.opposite ∈ shape.ends then Some (next, shape) else None

def farEnd (known: Map Position Shape) (at: Position) (leaving: Direction) (fuel: Nat): Option ChainEnd :=
  match fuel with
    | Zero => None
    | Succ rest =>
      match connectedNext known at leaving with
        | None => Some { tile = at, towards = leaving, length = 1 }
        | Some (next, shape) =>
          let onward <- shape.otherEnd leaving.opposite
          let far <- farEnd known next onward rest
          Some { far | length = far.length + 1 }

def chainEnds (known: Map Position Shape): Map LooseEnd ChainEnd :=
  def looseEnds (tile: Position) (shape: Shape): List (LooseEnd, ChainEnd) := shape.ends.filterMap (towards =>
    if (connectedNext known tile towards).isSome then None
    else
      let other <- shape.otherEnd towards
      let far <- farEnd known tile other known.size
      Some (({ tile, towards }: LooseEnd), far))
  known.toList.flatMap ((tile, shape) => looseEnds tile shape) |> .toMap

def pocketLoopLength (completion: Map Position Shape) (ends: Map LooseEnd ChainEnd) (start at: Position)
    (leaving: Direction) (fuel: Nat):
    Option Nat :=
  match fuel with
    | Zero => None
    | Succ rest =>
      let next <- at.step leaving
      if next == start then Some 1
      else
        match completion.get next with
          | Some shape =>
            let onward <- shape.otherEnd leaving.opposite
            let steps <- pocketLoopLength completion ends start next onward rest
            Some (steps + 1)
          | None =>
            let far <- ends.get { tile = next, towards = leaving.opposite }
            let after <- far.tile.step far.towards
            if after == start then Some (far.length + 1)
            else
              let shape <- completion.get after
              let onward <- shape.otherEnd far.towards.opposite
              let steps <- pocketLoopLength completion ends start after onward rest
              Some (far.length + 1 + steps)

def closesEarly (total: Nat) (ends: Map LooseEnd ChainEnd) (completion: Map Position Shape): Bool :=
  completion.toList.any ((start, shape) =>
    match shape.ends with
      | [leaving, .._] =>
        match pocketLoopLength completion ends start start leaving (completion.size + 1) with
          | Some length => length < total
          | None => False
      | [] => False)

def Shape.joining (from to: Direction): Option Shape :=
  Shape.all.toList.find (shape => from ∈ shape.ends && to ∈ shape.ends)

type Trail =
  | Loop (length: Nat)
  | OpenAt (gap: Position) (side: Direction) (length: Nat)

def Trail.longer (trail: Trail) (by: Nat): Trail := match trail with
  | Loop length => Loop (length + by)
  | OpenAt gap side length => OpenAt gap side (length + by)

def follow (store: Store Position Shape) (ends: Map LooseEnd ChainEnd) (start at: Position)
    (leaving: Direction) (fuel: Nat):
    Option Trail :=
  match fuel with
    | Zero => None
    | Succ rest =>
      let next <- at.step leaving
      if next == start then Some (Loop 1)
      else
        match ends.get { tile = next, towards = leaving.opposite } with
          | Some far =>
            let trail <- follow store ends start far.tile far.towards rest
            Some (trail.longer far.length)
          | None =>
            match store.value next with
              | Some shape =>
                let onward <- shape.otherEnd leaving.opposite
                let trail <- follow store ends start next onward rest
                Some (trail.longer 1)
              | None => Some (OpenAt next leaving.opposite 0)

def earlyLoopPrunings (total: Nat) (ends: Map LooseEnd ChainEnd) (pocket: Set Position)
    (store: Store Position Shape) (tile: Position):
    List (Pruning Position Shape) :=
  def prunings: Option (List (Pruning Position Shape)) :=
    let shape <- store.value tile
    let (one, other) <- match shape.ends with
      | [one, other] => Some (one, other)
      | _ => None
    let oneWay <- follow store ends tile tile one total
    match oneWay with
      | Loop length => Some (if length == total then [] else [Keep tile Set.empty])
      | OpenAt gap side length =>
        let otherWay <- follow store ends tile tile other total
        match otherWay with
          | OpenAt otherGap otherSide otherLength =>
            let closing <- Shape.joining side otherSide
            if gap == otherGap && gap ∈ pocket && length + otherLength + 2 < total then
              Some [Remove gap (Set.singleton closing)]
            else Some []
          | Loop _ => Some []
  prunings.getOrElse []

def noEarlyLoop (total: Nat) (ends: Map LooseEnd ChainEnd) (pocket: Set Position): Constraint Position Shape := {
  scope = pocket.toList,
  holds = completion => !closesEarly total ends completion,
  propagators = [
    {
      wake = WhenSettled,
      narrow = OfChanged (store changed => changed.toList.flatMap (earlyLoopPrunings total ends pocket store))
    }
  ]
}

def Board.pocketProblem (board: Board) (total: Nat) (known: Map Position Shape)
    (ends: Map LooseEnd ChainEnd) (pocket: Set Position):
    ConstraintProblem Position Shape :=
  def fitsKnown (position: Position) (shape: Shape): Bool := directions.all (direction =>
    match position.step direction |> .flatMap known.get with
      | Some neighbour => shape.connects direction == neighbour.connects direction.opposite
      | None => True)
  def pocketLinks (position: Position): List (Constraint Position Shape) := [Right, Down].filterMap (direction =>
    position.step direction
      |> .filter (∈ pocket)
      |> .map (neighbour => makeConnectivityConstraint position neighbour direction))
  {
    variables = pocket.toList,
    values = position => Among (board.getCandidateShapes position |> .filter (fitsKnown position)),
    constraints = [..pocket.toList.flatMap pocketLinks, noEarlyLoop total ends pocket]
  }

def agreedShapes (pocket: Set Position) (survivors: List (Map Position Shape)): List (Position, Shape) :=
  pocket.toList.filterMap (tile =>
    match survivors.map (.get tile) |> .unique with
      | [Some shape] => Some (tile, shape)
      | _ => None)

def Board.settlePockets (board: Board) (total: Nat) (known: Map Position Shape) (rounds: Nat):
    {Fail} Map Position Shape :=
  match rounds with
    | Zero => Fail.fail "the pockets didn't settle"
    | Succ rest =>
      let open := board.grid.positions.filter (position => board.isUnobstructed position && (known.get position).isNone)
      if open.isEmpty then known
      else
        let openSet := open.toSet
        let pockets :=
          Graph.fromEdges
            (position =>
              directions.filterMap position.step |> .filter (∈ openSet) |> .map (neighbour => (neighbour, 1)))
            open
            |> .components
        let ends := chainEnds known
        let agreed := pockets.flatMap (pocket =>
          match (board.pocketProblem total known ends pocket).solutions with
            | Complete found => agreedShapes pocket found
            | Unbounded _ _ => [])
        if agreed.isEmpty then Fail.fail "no pocket could be settled"
        else board.settlePockets total (known.union agreed.toMap) rest

def solvePart2 (board: Board): {Fail} Nat :=
  let total := board.grid.positionsWhere (.isUnobstructed) |> .length
  let shapes := board.settlePockets total board.deduceShapes (total + 1)
  Fail.ensure (isSingleLoop shapes) "the repaired board isn't a single loop"
  totalPrintTime shapes
