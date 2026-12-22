-- 2021 day 15 as `Aoc.Year2021.Day15` runs it, with the library code it calls copied
-- in and the proofs left out: std's `Graph.distances` with a numbering
-- (Graph/Search.sw) and Aoc.Common's `boxGraph`, `boxNumbering` and `Grid.lookupOr`.
-- The base of the SW-7482 ladder: each dij-m*.sw changes one thing from the one before.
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

type Graph (v: Type) = { edges: v → List (v, Nat) }

type Numbering (v: Type) = {
  size: Nat,
  number: v → Option Nat,
  decode: Nat → Option v
}

type Costs (v: Type) (t: Type) = {
  empty: t,
  get: t → v → Option Nat,
  set: t → v → Nat → t
}

type Table (v: Type) [auto ord: Ord v] = {
  cells: Array (Option Nat),
  rest: Map v Nat
}

@[noReceiver]
def Table.get [auto ord: Ord v] (numbering: Numbering v) (table: Table v) (vertex: v): Option Nat :=
  match numbering.number vertex with
    | Some i => table.cells.getOr i None
    | None => table.rest.get vertex

@[noReceiver]
def Table.set [auto ord: Ord v] (numbering: Numbering v) (table: Table v) (vertex: v) (cost: Nat): Table v :=
  match numbering.number vertex with
    | Some i =>
      match table with
        | { cells, rest } => { cells = cells.set i (Some cost), rest }
    | None =>
      match table with
        | { cells, rest } => { cells, rest = rest.insert vertex cost }

def numberedCosts [auto ord: Ord v] (numbering: Numbering v): Costs v (Table v) := {
  empty = { cells = Array.replicate numbering.size None, rest = Map.empty },
  get = table vertex => Table.get numbering table vertex,
  set = table vertex cost => Table.set numbering table vertex cost
}

def Costs.has (costs: Costs v t) (table: t) (vertex: v): Bool := match costs.get table vertex with
  | Some _ => True
  | None => False

def improves (costs: Costs v t) (best: t) (vertex: v) (total: Nat): Bool := match costs.get best vertex with
  | None => True
  | Some known => total < known

def relaxEdges [auto ord: Ord v] (costs: Costs v t) (cost: Nat):
    (edges: List (v, Nat)) → (queue: Set (Nat, v)) → (best: t) → (Set (Nat, v), t)
  | [], queue, best => (queue, best)
  | [(next, weight), ..rest], queue, best =>
    if improves costs best next (cost + weight) then
      relaxEdges costs cost rest (queue.insert (cost + weight, next)) (costs.set best next (cost + weight))
    else relaxEdges costs cost rest queue best

def searchFrom [auto ord: Ord v] (graph: Graph v) (costs: Costs v t):
    (fuel: Nat) → (settled: t) → (best: t) → (popped: Option ((Nat, v), Set (Nat, v))) → t
  | Zero, settled, best, popped => settled
  | Succ fuel, settled, best, None => settled
  | Succ fuel, settled, best, Some ((cost, vertex), rest) =>
    if costs.has settled vertex then searchFrom graph costs fuel settled best rest.popMin
    else
      let relaxed := relaxEdges costs cost (graph.edges vertex) rest best
      searchFrom graph costs fuel (costs.set settled vertex cost) relaxed.snd relaxed.fst.popMin

def distancesWith [auto ord: Ord v] (graph: Graph v) (costs: Costs v t) (fuel: Nat) (sources: List (v, Nat)): t :=
  let start := relaxEdges costs 0 sources Set.empty costs.empty
  searchFrom graph costs fuel costs.empty start.snd start.fst.popMin

def Numbering.entries (numbering: Numbering v): (start: Nat) → (cells: List (Option Nat)) → List (v, Nat)
  | _, [] => []
  | start, [None, ..rest] => numbering.entries (start + 1) rest
  | start, [Some cost, ..rest] =>
    match numbering.decode start with
      | Some vertex => [(vertex, cost), ..numbering.entries (start + 1) rest]
      | None => numbering.entries (start + 1) rest

def distances [auto ord: Ord v] (graph: Graph v) (numbering: Numbering v) (sources: List (v, Nat)): Map v Nat :=
  let table := distancesWith graph (numberedCosts numbering) (8 * numbering.size + 8) sources
  (numbering.entries 0 table.cells.toList ++ table.rest.toList).toMap

def stepEdges (stepCost: Position → Option Nat) (position: Position): List (Position, Nat) :=
  position.neighbours.filterMap (next => stepCost next |> .map (cost => (next, cost)))

def boxStepCost (height width: Nat) (cost: Position → Nat) (position: Position): Option Nat :=
  if position.within height width then Some (cost position) else None

def boxGraph (height width: Nat) (cost: Position → Nat): Graph Position :=
  { edges = position => stepEdges (boxStepCost height width cost) position }

def boxNumbering (height width: Nat): Numbering Position := {
  size = height * width,
  number = position => if position.within height width then Some (position.row * width + position.column) else None,
  decode = number => Some { row = number / width, column = number % width }
}

type Cave = { rows: List (List Nat), height: Nat, width: Nat }

def parseCave (input: Text): Cave :=
  let rows := input.lines.filter (row => row.length != 0) |> .map (row => row.toList.map (c => c.toNat - 48))
  let width := match rows with
    | [] => 0
    | [row, .._] => row.length
  { rows, height = rows.length, width }

type RiskMap = { height: Nat, width: Nat, level: Position → Nat }

def RiskMap.lowestRisk (risks: RiskMap): Nat :=
  distances (boxGraph risks.height risks.width risks.level) (boxNumbering risks.height risks.width) [
    (({ row = 0, column = 0 }: Position), 0)
  ]
    |> .getOr { row = risks.height - 1, column = risks.width - 1 } 0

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
