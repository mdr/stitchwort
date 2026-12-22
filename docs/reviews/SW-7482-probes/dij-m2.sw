-- 2021 day 15 as `Aoc.Year2021.Day15` runs it, with the library code it calls copied
-- in and the proofs left out: std's `Graph.distances` with a numbering
-- (Graph/Search.sw) and Aoc.Common's `boxGraph`, `boxNumbering` and `Grid.lookupOr`.
-- m2: m1, with the search copied for this caller: the vertex is `Position`, and the cost table's and
-- the numbering's functions are called by name, not through records of functions.
import Std (Array, Fail, IO, List, Map, Nat, Option, Set, Text)

type Position = { row: Nat, column: Nat }

type Direction = | Up | Right | Down | Left

def directions: List Direction := [Up, Right, Down, Left]

def Position.step (position: Position): Direction → Option Position
  | Up =>
    position.row
      |> match some
        | Succ above => { position | row = above }
  | Right => Some { position | column = position.column + 1 }
  | Down => Some { position | row = position.row + 1 }
  | Left =>
    position.column
      |> match some
        | Succ before => { position | column = before }

def Position.neighbours (position: Position): List Position := directions.filterMap position.step

def Position.within (position: Position) (height width: Nat): Bool := position.row < height && position.column < width

type Graph = { edges: Position → List (Position, Nat) }

type Table = { cells: Array (Option Nat), rest: Map Position Nat }

def numberOf (height width: Nat) (position: Position): Option Nat :=
  if position.within height width then Some (position.row * width + position.column) else None

@[noReceiver]
def Table.get (height width: Nat) (table: Table) (vertex: Position): Option Nat :=
  match numberOf height width vertex with
    | Some i => table.cells.getOr i None
    | None => table.rest.get vertex

@[noReceiver]
def Table.set (height width: Nat) (table: Table) (vertex: Position) (cost: Nat): Table :=
  match numberOf height width vertex with
    | Some i =>
      match table with
        | { cells, rest } => { cells = cells.set i (Some cost), rest }
    | None =>
      match table with
        | { cells, rest } => { cells, rest = rest.insert vertex cost }

@[noReceiver]
def Table.has (height width: Nat) (table: Table) (vertex: Position): Bool :=
  match Table.get height width table vertex with
    | Some _ => True
    | None => False

def improves (height width: Nat) (best: Table) (vertex: Position) (total: Nat): Bool :=
  match Table.get height width best vertex with
    | None => True
    | Some known => total < known

def relaxEdges (height width cost: Nat):
    (edges: List (Position, Nat)) → (queue: Set (Nat, Position)) → (best: Table) → (Set (Nat, Position), Table)
  | [], queue, best => (queue, best)
  | [(next, weight), ..rest], queue, best =>
    if improves height width best next (cost + weight) then
      relaxEdges height width cost rest
        (queue.insert (cost + weight, next))
        (Table.set height width best next (cost + weight))
    else relaxEdges height width cost rest queue best

def searchFrom (graph: Graph) (height width: Nat):
    (fuel: Nat) → (settled: Table) → (best: Table) → (popped: Option ((Nat, Position), Set (Nat, Position))) → Table
  | Zero, settled, best, popped => settled
  | Succ fuel, settled, best, None => settled
  | Succ fuel, settled, best, Some ((cost, vertex), rest) =>
    if Table.has height width settled vertex then searchFrom graph height width fuel settled best rest.popMin
    else
      let relaxed := relaxEdges height width cost (graph.edges vertex) rest best
      searchFrom graph height width fuel (Table.set height width settled vertex cost) relaxed.snd relaxed.fst.popMin

def distances (graph: Graph) (height width: Nat) (sources: List (Position, Nat)): Table :=
  let empty: Table := { cells = Array.replicate (height * width) None, rest = Map.empty }
  let start := relaxEdges height width 0 sources Set.empty empty
  searchFrom graph height width (8 * height * width + 8) empty start.snd start.fst.popMin

def stepEdges (stepCost: Position → Option Nat) (position: Position): List (Position, Nat) :=
  position.neighbours.filterMap (next => stepCost next |> .map (cost => (next, cost)))

def boxStepCost (height width: Nat) (cost: Position → Nat) (position: Position): Option Nat :=
  if position.within height width then Some (cost position) else None

def boxGraph (height width: Nat) (cost: Position → Nat): Graph :=
  { edges = position => stepEdges (boxStepCost height width cost) position }

type Cave = { rows: List (List Nat), height: Nat, width: Nat }

def parseCave (input: Text): Cave :=
  let rows := input.lines.filter (row => row.length != 0) |> .map (row => row.toList.map (c => c.toNat - 48))
  let width := match rows with
    | [] => 0
    | [row, .._] => row.length
  { rows, height = rows.length, width }

type RiskMap = { height: Nat, width: Nat, level: Position → Nat }

def RiskMap.lowestRisk (risks: RiskMap): Nat :=
  let table := distances (boxGraph risks.height risks.width risks.level) risks.height risks.width [
    (({ row = 0, column = 0 }: Position), 0)
  ]
  Table.get risks.height risks.width table { row = risks.height - 1, column = risks.width - 1 } |> .getOrElse 0

def Cave.levels (cave: Cave): Position → Nat :=
  let table := cave.rows.map (.toArray) |> .toArray
  position => table.getOr position.row Array.empty |> .getOr position.column 0

def Cave.risks (cave: Cave): RiskMap := { height = cave.height, width = cave.width, level = cave.levels }

def wrap (level: Nat): Nat := if level > 9 then level - 9 else level

def Cave.tiled (cave: Cave): RiskMap :=
  let find := cave.levels
  let height := cave.height
  let width := cave.width
  {
    height = 5 * height,
    width = 5 * width,
    level = position =>
      let base := find { row = position.row % height, column = position.column % width }
      wrap (base + (position.row / height + position.column / width))
  }

def main(): {IO, Fail} () :=
  let cave := parseCave IO.readAll()
  IO.print "Part 1: ${cave.risks.lowestRisk}"
  IO.print "Part 2: ${cave.tiled.lowestRisk}"
