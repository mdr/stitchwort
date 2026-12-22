-- 2021 day 15 as `Aoc.Year2021.Day15` runs it, with the library code it calls copied
-- in and the proofs left out: std's `Graph.distances` with a numbering
-- (Graph/Search.sw) and Aoc.Common's `boxGraph`, `boxNumbering` and `Grid.lookupOr`.
-- m3: m2, with the edges never made into lists: each neighbour is relaxed as it is found.
import Std (Array, Fail, IO, List, Map, Nat, Option, Set, Text)

type Position = { row: Nat, column: Nat }

def Position.within (position: Position) (height width: Nat): Bool := position.row < height && position.column < width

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

def relaxOne (height width: Nat) (level: Position → Nat) (cost: Nat) (next: Position)
    (queue: Set (Nat, Position)) (best: Table):
    (Set (Nat, Position), Table) :=
  if next.within height width then
    let total := cost + level next
    if improves height width best next total then (queue.insert (total, next), Table.set height width best next total)
    else (queue, best)
  else (queue, best)

def relaxAround (height width: Nat) (level: Position → Nat) (cost: Nat) (at: Position)
    (queue: Set (Nat, Position)) (best: Table):
    (Set (Nat, Position), Table) :=
  let up := match at.row with
    | Zero => (queue, best)
    | Succ above => relaxOne height width level cost { at | row = above } queue best
  let right := relaxOne height width level cost { at | column = at.column + 1 } up.fst up.snd
  let down := relaxOne height width level cost { at | row = at.row + 1 } right.fst right.snd
  match at.column with
    | Zero => down
    | Succ before => relaxOne height width level cost { at | column = before } down.fst down.snd

def searchFrom (height width: Nat) (level: Position → Nat):
    (fuel: Nat) → (settled: Table) → (best: Table) → (popped: Option ((Nat, Position), Set (Nat, Position))) → Table
  | Zero, settled, best, popped => settled
  | Succ fuel, settled, best, None => settled
  | Succ fuel, settled, best, Some ((cost, vertex), rest) =>
    if Table.has height width settled vertex then searchFrom height width level fuel settled best rest.popMin
    else
      let relaxed := relaxAround height width level cost vertex rest best
      searchFrom height width level fuel (Table.set height width settled vertex cost) relaxed.snd relaxed.fst.popMin

def distances (height width: Nat) (level: Position → Nat) (sources: List (Position, Nat)): Table :=
  let empty: Table := { cells = Array.replicate (height * width) None, rest = Map.empty }
  let start := relaxEdges height width 0 sources Set.empty empty
  searchFrom height width level (8 * height * width + 8) empty start.snd start.fst.popMin

type Cave = { rows: List (List Nat), height: Nat, width: Nat }

def parseCave (input: Text): Cave :=
  let rows := input.lines.filter (row => row.length != 0) |> .map (row => row.toList.map (c => c.toNat - 48))
  let width := match rows with
    | [] => 0
    | [row, .._] => row.length
  { rows, height = rows.length, width }

type RiskMap = { height: Nat, width: Nat, level: Position → Nat }

def RiskMap.lowestRisk (risks: RiskMap): Nat :=
  let table := distances risks.height risks.width risks.level [(({ row = 0, column = 0 }: Position), 0)]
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
