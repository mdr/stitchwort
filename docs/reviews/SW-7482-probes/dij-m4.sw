-- 2021 day 15 as `Aoc.Year2021.Day15` runs it, with the library code it calls copied
-- in and the proofs left out: std's `Graph.distances` with a numbering
-- (Graph/Search.sw) and Aoc.Common's `boxGraph`, `boxNumbering` and `Grid.lookupOr`.
-- m4: m3, with the queue a set of numbers, `cost * size + row * width + column`, not of (cost, position) pairs.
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

def relaxOne (height width: Nat) (level: Position → Nat) (cost: Nat) (next: Position) (queue: Set Nat) (best: Table):
    (Set Nat, Table) :=
  if next.within height width then
    let total := cost + level next
    if improves height width best next total then
      (
        queue.insert (total * (height * width) + (next.row * width + next.column)),
        Table.set height width best next total
      )
    else (queue, best)
  else (queue, best)

def relaxAround (height width: Nat) (level: Position → Nat) (cost: Nat) (at: Position) (queue: Set Nat) (best: Table):
    (Set Nat, Table) :=
  let up := match at.row with
    | Zero => (queue, best)
    | Succ above => relaxOne height width level cost { at | row = above } queue best
  let right := relaxOne height width level cost { at | column = at.column + 1 } up.fst up.snd
  let down := relaxOne height width level cost { at | row = at.row + 1 } right.fst right.snd
  match at.column with
    | Zero => down
    | Succ before => relaxOne height width level cost { at | column = before } down.fst down.snd

def searchFrom (height width: Nat) (level: Position → Nat):
    (fuel: Nat) → (settled: Table) → (best: Table) → (popped: Option (Nat, Set Nat)) → Table
  | Zero, settled, best, popped => settled
  | Succ fuel, settled, best, None => settled
  | Succ fuel, settled, best, Some (key, rest) =>
    let cost := key / (height * width)
    let number := key % (height * width)
    let vertex: Position := { row = number / width, column = number % width }
    if Table.has height width settled vertex then searchFrom height width level fuel settled best rest.popMin
    else
      let relaxed := relaxAround height width level cost vertex rest best
      searchFrom height width level fuel (Table.set height width settled vertex cost) relaxed.snd relaxed.fst.popMin

def distances (height width: Nat) (level: Position → Nat): Table :=
  let empty: Table := { cells = Array.replicate (height * width) None, rest = Map.empty }
  let start: Position := { row = 0, column = 0 }
  searchFrom height width level
    (8 * height * width + 8)
    empty
    (Table.set height width empty start 0)
    (Set.empty.insert 0 |> .popMin)

type Cave = { rows: List (List Nat), height: Nat, width: Nat }

def parseCave (input: Text): Cave :=
  let rows := input.lines.filter (row => row.length != 0) |> .map (row => row.toList.map (c => c.toNat - 48))
  let width := match rows with
    | [] => 0
    | [row, .._] => row.length
  { rows, height = rows.length, width }

type RiskMap = { height: Nat, width: Nat, level: Position → Nat }

def RiskMap.lowestRisk (risks: RiskMap): Nat :=
  let table := distances risks.height risks.width risks.level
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
