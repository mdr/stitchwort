-- 2021 day 15 as `Aoc.Year2021.Day15` runs it, with the library code it calls copied
-- in and the proofs left out: std's `Graph.distances` with a numbering
-- (Graph/Search.sw) and Aoc.Common's `boxGraph`, `boxNumbering` and `Grid.lookupOr`.
-- m5: m4, with one array of costs, a large number for 'none', in place of two arrays of `Option Nat`
-- (best so far, and settled). What is left to dijkstra-plain.sw is the `Position` records and the
-- levels kept as an array of rows behind a function.
import Std (Array, Fail, IO, List, Map, Nat, Option, Set, Text)

type Position = { row: Nat, column: Nat }

def Position.within (position: Position) (height width: Nat): Bool := position.row < height && position.column < width

def relaxOne (height width: Nat) (level: Position → Nat) (cost: Nat) (next: Position)
    (queue: Set Nat) (best: Array Nat):
    (Set Nat, Array Nat) :=
  if next.within height width then
    let total := cost + level next
    let number := next.row * width + next.column
    if total < best.getOr number 0 then (queue.insert (total * (height * width) + number), best.set number total)
    else (queue, best)
  else (queue, best)

def relaxAround (height width: Nat) (level: Position → Nat) (cost: Nat) (at: Position)
    (queue: Set Nat) (best: Array Nat):
    (Set Nat, Array Nat) :=
  let up := match at.row with
    | Zero => (queue, best)
    | Succ above => relaxOne height width level cost { at | row = above } queue best
  let right := relaxOne height width level cost { at | column = at.column + 1 } up.fst up.snd
  let down := relaxOne height width level cost { at | row = at.row + 1 } right.fst right.snd
  match at.column with
    | Zero => down
    | Succ before => relaxOne height width level cost { at | column = before } down.fst down.snd

def searchFrom (height width: Nat) (level: Position → Nat):
    (fuel: Nat) → (best: Array Nat) → (popped: Option (Nat, Set Nat)) → Array Nat
  | Zero, best, popped => best
  | Succ fuel, best, None => best
  | Succ fuel, best, Some (key, rest) =>
    let cost := key / (height * width)
    let number := key % (height * width)
    if cost > best.getOr number 0 then searchFrom height width level fuel best rest.popMin
    else
      let relaxed := relaxAround height width level cost { row = number / width, column = number % width } rest best
      searchFrom height width level fuel relaxed.snd relaxed.fst.popMin

def distances (height width: Nat) (level: Position → Nat): Array Nat :=
  let best := (Array.replicate (height * width) 1152921504606846976).set 0 0
  searchFrom height width level (8 * height * width + 8) best (Set.empty.insert 0 |> .popMin)

type Cave = { rows: List (List Nat), height: Nat, width: Nat }

def parseCave (input: Text): Cave :=
  let rows := input.lines.filter (row => row.length != 0) |> .map (row => row.toList.map (c => c.toNat - 48))
  let width := match rows with
    | [] => 0
    | [row, .._] => row.length
  { rows, height = rows.length, width }

type RiskMap = { height: Nat, width: Nat, level: Position → Nat }

def RiskMap.lowestRisk (risks: RiskMap): Nat :=
  distances risks.height risks.width risks.level |> .getOr (risks.height * risks.width - 1) 0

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
