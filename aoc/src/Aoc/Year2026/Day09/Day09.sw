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
  let grid := IO.readAll() |> parseBoard
  IO.print "Part 1: ${solvePart1 grid}"
  IO.print "Part 2: ${solvePart2 grid}"

type Shape = | Vertical | Horizontal | DownRight | DownLeft | UpRight | UpLeft

def Shape.all: Set Shape := [Vertical, Horizontal, DownRight, DownLeft, UpRight, UpLeft].toSet

type Ends = { one: Direction, other: Direction }

def Ends.toList (ends: Ends): List Direction := [ends.one, ends.other]

def Shape.ends (shape: Shape): Ends := match shape with
  | Vertical => { one = Up, other = Down }
  | Horizontal => { one = Left, other = Right }
  | DownRight => { one = Down, other = Right }
  | DownLeft => { one = Down, other = Left }
  | UpRight => { one = Up, other = Right }
  | UpLeft => { one = Up, other = Left }

def Shape.connects (shape: Shape) (direction: Direction): Bool :=
  direction == shape.ends.one || direction == shape.ends.other

def Shape.otherEnd (shape: Shape) (arrivedFrom: Direction): Option Direction :=
  let ends := shape.ends
  if arrivedFrom == ends.one then Some ends.other
  else if arrivedFrom == ends.other then Some ends.one
  else None

def Shape.meets (mine theirs: Shape) (direction: Direction): Bool :=
  mine.connects direction == theirs.connects direction.opposite

def Shape.joining (from to: Direction): Option Shape :=
  Shape.all.find (shape => shape.connects from && shape.connects to)

def Shape.printTime (shape: Shape): Nat := match shape with
  | Vertical => 2
  | Horizontal => 3
  | DownRight => 5
  | DownLeft => 7
  | UpRight => 11
  | UpLeft => 13

type Tile = | Obstruction | Damaged | Trace (shape: Shape)

def Tile.isUnobstructed (tile: Tile): Bool := tile != Obstruction

def parseBoard (input: Text): {Fail} Grid Tile :=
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

--| `tileAt` is `grid.at` through a table built once: the solver looks tiles up many times, and `grid.at`
--| walks the rows as lists.
type Board = { grid: Grid Tile, tileAt: Position → Option Tile }

def Board.ofGrid (grid: Grid Tile): Board := { grid, tileAt = grid.lookup }

def Board.isUnobstructed (board: Board) (position: Position): Bool := board.tileAt position |> .any (.isUnobstructed)

def Board.unobstructedPositions (board: Board): List Position := board.grid.positionsWhere (.isUnobstructed)

def Board.findUnobstructedNeighbour (board: Board) (position: Position) (direction: Direction): Option Position :=
  position.step direction |> .filter board.isUnobstructed

def Board.getCandidateShapes (board: Board) (position: Position): Set Shape :=
  def Shape.fitsHere (shape: Shape): Bool :=
    shape.ends.toList.all (direction => (board.findUnobstructedNeighbour position direction).isSome)
  let shapes := match board.tileAt position with
    | Some (Trace shape) => Set.singleton shape
    | _ => Shape.all
  shapes.filter (.fitsHere)

def makeConnectivityConstraint (from to: Position) (direction: Direction): Constraint Position Shape :=
  Constraint.link from to (mine theirs => mine.meets theirs direction) [Propagator.full]

def linksWithin (inPlay: Position → Bool) (position: Position): List (Constraint Position Shape) :=
  [Right, Down].filterMap (direction =>
    position.step direction
      |> .filter inPlay
      |> .map (neighbour => makeConnectivityConstraint position neighbour direction))

def Board.asConstraintProblem (board: Board): ConstraintProblem Position Shape :=
  let unobstructedPositions := board.unobstructedPositions
  let candidateShapes := Map.fromKeys unobstructedPositions.toSet board.getCandidateShapes
  {
    variables = unobstructedPositions.toSet,
    values = position => Among (candidateShapes.getOr position Set.empty),
    constraints = unobstructedPositions.flatMap (linksWithin board.isUnobstructed),
    numbering = board.grid.numbering
  }

def positionFactor (position: Position): Nat := 1 + position.row + 1000 * position.column

def totalPrintTime (shapes: Map Position Shape): Nat :=
  shapes.sumBy (position shape => shape.printTime * positionFactor position)

def Board.deduceShapes (board: Board): {Fail} Map Position Shape := match board.asConstraintProblem.deduce with
  | Deduced known => known
  | Conflict position _ => Fail.fail "no shape fits row ${position.row + 1}, column ${position.column + 1}"

def solvePart1 (grid: Grid Tile): {Fail} Nat := (Board.ofGrid grid).deduceShapes |> totalPrintTime

type LooseEnd = { tile: Position, towards: Direction }

type ChainEnd = { tile: Position, towards: Direction, length: Nat }

type Trail =
  | Loop (length: Nat)
  | OpenAt (gap: Position) (side: Direction) (length: Nat)

def Trail.longer (trail: Trail) (by: Nat): Trail := match trail with
  | Loop length => Loop (length + by)
  | OpenAt gap side length => OpenAt gap side (length + by)

def Trail.loopLength: Trail → Option Nat := match some | Loop length => length

def follow (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at: Position)
    (leaving: Direction) (unvisited: Set Position):
    Option Trail
    decreasing unvisited.size
:=
  let next <- at.step leaving
  if next == start then
    let shape <- shapeAt start
    if shape.connects leaving.opposite then Some (Loop 1) else None
  else
    match chains.get { tile = next, towards = leaving.opposite } with
      | Some far =>
        if present: next ∈ unvisited then
          let trail <- follow shapeAt chains start far.tile far.towards
            (unvisited.remove next)
            [decreasing := Set.removeSmaller unvisited next present]
          Some (trail.longer far.length)
        else None
      | None =>
        match shapeAt next with
          | Some shape =>
            if present: next ∈ unvisited then
              let onward <- shape.otherEnd leaving.opposite
              let trail <- follow shapeAt chains start next onward
                (unvisited.remove next)
                [decreasing := Set.removeSmaller unvisited next present]
              Some (trail.longer 1)
            else None
          | None => Some (OpenAt next leaving.opposite 0)

def isSingleLoop (shapes: Map Position Shape): Bool :=
  let loopLength: Option Nat :=
    let (start, shape) <- shapes.min
    let trail <- follow shapes.get Map.empty start start shape.ends.one shapes.keySet
    trail.loopLength
  loopLength == Some shapes.size

def connectedNext (known: Map Position Shape) (at: Position) (leaving: Direction): Option (Position, Shape) :=
  let next <- at.step leaving
  let shape <- known.get next
  if shape.connects leaving.opposite then Some (next, shape) else None

def farEnd (known: Map Position Shape) (at: Position) (leaving: Direction) (unvisited: Set Position): Option ChainEnd
    decreasing unvisited.size
:=
  match connectedNext known at leaving with
    | None => Some { tile = at, towards = leaving, length = 1 }
    | Some (next, shape) =>
      if present: next ∈ unvisited then
        let onward <- shape.otherEnd leaving.opposite
        let far <- farEnd known next onward
          (unvisited.remove next)
          [decreasing := Set.removeSmaller unvisited next present]
        Some { far | length = far.length + 1 }
      else None

def chainEnds (known: Map Position Shape): Map LooseEnd ChainEnd :=
  let tiles := known.keySet
  def looseEnds (tile: Position) (shape: Shape): List (LooseEnd, ChainEnd) := shape.ends.toList.filterMap (towards =>
    if (connectedNext known tile towards).isSome then None
    else
      let other <- shape.otherEnd towards
      let far <- farEnd known tile other (tiles.remove tile)
      Some ({ tile, towards }, far))
  known.flatMapToList looseEnds |> .toMap

def closesEarly (loopTiles: Set Position) (chains: Map LooseEnd ChainEnd) (completion: Map Position Shape): Bool :=
  completion.any (start shape =>
    follow completion.get chains start start shape.ends.one loopTiles
      |> matches | Some (Loop length) if length < loopTiles.size)

def earlyLoopPrunings (loopTiles: Set Position) (chains: Map LooseEnd ChainEnd) (pocket: Set Position)
    (store: Store Position Shape) (tile: Position):
    List (Pruning Position Shape) :=
  def prunings: Option (List (Pruning Position Shape)) :=
    let shape <- store.value tile
    let oneWay <- follow store.value chains tile tile shape.ends.one loopTiles
    match oneWay with
      | Loop length => Some (if length == loopTiles.size then [] else [Keep tile Set.empty])
      | OpenAt gap side length =>
        let otherWay <- follow store.value chains tile tile shape.ends.other loopTiles
        match otherWay with
          | OpenAt otherGap otherSide otherLength =>
            let closing <- Shape.joining side otherSide
            if gap == otherGap && gap ∈ pocket && length + otherLength + 2 < loopTiles.size then
              Some [Remove gap (Set.singleton closing)]
            else Some []
          | Loop _ => Some []
  prunings.getOrElse []

def noEarlyLoop (loopTiles: Set Position) (chains: Map LooseEnd ChainEnd) (pocket: Set Position):
    Constraint Position Shape :=
  {
    scope = pocket.toList,
    holds = completion => !closesEarly loopTiles chains completion,
    propagators = [
      {
        wake = WhenSettled,
        narrow = OfChanged (store changed => changed.toList.flatMap (earlyLoopPrunings loopTiles chains pocket store))
      }
    ]
  }

def Board.pocketProblem (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (chains: Map LooseEnd ChainEnd) (pocket: Set Position):
    ConstraintProblem Position Shape :=
  def fitsKnown (position: Position) (shape: Shape): Bool := directions.all (direction =>
    position.step direction |> .flatMap known.get |> .all (neighbour => shape.meets neighbour direction))
  {
    variables = pocket,
    values = position => Among (board.getCandidateShapes position |> .filter (fitsKnown position)),
    constraints = [..pocket.toList.flatMap (linksWithin (∈ pocket)), noEarlyLoop loopTiles chains pocket]
  }

def agreedShapes (pocket: Set Position) (survivors: List (Map Position Shape)): List (Position, Shape) :=
  pocket.toList.filterMap (tile => survivors.map (.get tile) |> .unique |> match some | [Some shape] => (tile, shape))

def Board.openTiles (board: Board) (known: Map Position Shape): Set Position :=
  board.unobstructedPositions.toSet.filter (∉ known)

def Board.searchRest (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (chains: Map LooseEnd ChainEnd) (open: Set Position):
    {Fail} Map Position Shape :=
  match (board.pocketProblem loopTiles known chains open).solutionsUpTo 2 with
    | Complete [rest] => known.union rest
    | Complete [] => Fail.fail "no single loop completes the board"
    | Complete _ => Fail.fail "more than one single loop completes the board"
    | Unbounded _ _ => Fail.fail "the remaining tiles aren't bounded"

--| What one round of `settlePockets` knows: `known`, and each shape on which every completion of its
--| pocket of `open` tiles agrees.
def Board.settleRound (board: Board) (loopTiles: Set Position) (known: Map Position Shape) (open: Set Position):
    Map Position Shape :=
  let pockets :=
    Graph.fromNeighbours (position => directions.filterMap position.step |> .filter (∈ open)) open.toList |> .components
  let chains := chainEnds known
  let agreed := pockets.flatMap (pocket =>
    match (board.pocketProblem loopTiles known chains pocket).solutions with
      | Complete found => agreedShapes pocket found
      | Unbounded _ _ => [])
  known.union agreed.toMap

def Board.settlePockets (board: Board) (loopTiles: Set Position) (known: Map Position Shape): {Fail} Map Position Shape
    decreasing (board.openTiles known).size
:=
  let open := board.openTiles known
  if open.isEmpty then known
  else
    let settled := board.settleRound loopTiles known open
    if (board.openTiles settled).size < open.size then board.settlePockets loopTiles settled
    else board.searchRest loopTiles known (chainEnds known) open

def solvePart2 (grid: Grid Tile): {Fail} Nat :=
  let board := Board.ofGrid grid
  let loopTiles := board.unobstructedPositions.toSet
  let shapes := board.settlePockets loopTiles board.deduceShapes
  Fail.ensure (isSingleLoop shapes) "the repaired board isn't a single loop"
  totalPrintTime shapes
