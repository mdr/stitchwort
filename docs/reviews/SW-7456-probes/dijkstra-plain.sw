-- 2021 day 15 written as bench/compare/lean/Compare/Dijkstra.lean is: the
-- levels in a flat array, the queue an ordered set of numbers packing
-- (distance, position) as `distance * size + position`, the level a function
-- of row and column. Same input and answers as `Aoc.Year2021.Day15.main`.
-- It differs from the Lean program in using fuel for the loop and std's
-- `Set` for Lean's `TreeSet`. (SW-7456: splits dijkstra's gap to Lean into
-- "a different program" and "the same program compiled by us".)
import Std (Array, Fail, IO, List, Nat, Option, Set, Text)

type Cave = { height: Nat, width: Nat, levels: Array Nat }

def parseCave (input: Text): Cave :=
  let rows := input.lines.filter (row => row.length != 0)
  let width := match rows with
    | [] => 0
    | [row, .._] => row.length
  {
    height = rows.length,
    width = width,
    levels = Array.fromList (rows.flatMap (row => row.toList.map (c => c.toNat - 48)))
  }

type RiskMap = { height: Nat, width: Nat, size: Nat, level: Nat → Nat → Nat }

def Cave.risks (cave: Cave): RiskMap := {
  height = cave.height,
  width = cave.width,
  size = cave.height * cave.width,
  level = row column => cave.levels.getOr (row * cave.width + column) 0
}

def Cave.tiled (cave: Cave): RiskMap := {
  height = 5 * cave.height,
  width = 5 * cave.width,
  size = 25 * cave.height * cave.width,
  level = row column =>
    let base := cave.levels.getOr (row % cave.height * cave.width + column % cave.width) 0
    let raised := base + (row / cave.height + column / cave.width)
    if raised > 9 then raised - 9 else raised
}

--| One neighbour: if it is on the map and cheaper through here, record it.
def relax (risks: RiskMap) (cost: Nat) (valid: Bool) (r c: Nat) (distance: Array Nat) (queue: Set Nat):
    (Array Nat, Set Nat) :=
  if valid then
    let there := r * risks.width + c
    let through := cost + risks.level r c
    if through < distance.getOr there 0 then (distance.set there through, queue.insert (through * risks.size + there))
    else (distance, queue)
  else (distance, queue)

def relaxAll (risks: RiskMap) (cost row column: Nat) (distance: Array Nat) (queue: Set Nat): (Array Nat, Set Nat) :=
  match relax risks cost (row > 0) (row - 1) column distance queue with
    | (d1, q1) =>
      match relax risks cost (row + 1 < risks.height) (row + 1) column d1 q1 with
        | (d2, q2) =>
          match relax risks cost (column > 0) row (column - 1) d2 q2 with
            | (d3, q3) => relax risks cost (column + 1 < risks.width) row (column + 1) d3 q3

def search: Nat → RiskMap → Array Nat → Set Nat → Nat
  | Zero, risks, distance, queue => distance.getOr (risks.size - 1) 0
  | Succ fuel, risks, distance, queue =>
    match queue.popMin with
      | None => distance.getOr (risks.size - 1) 0
      | Some (key, rest) =>
        let here := key % risks.size
        let cost := key / risks.size
        if cost > distance.getOr here 0 then search fuel risks distance rest
        else
          match relaxAll risks cost (here / risks.width) (here % risks.width) distance rest with
            | (d, q) => search fuel risks d q

def RiskMap.lowestRisk (risks: RiskMap): Nat :=
  let infinity := 1152921504606846976
  let distance := (Array.replicate risks.size infinity).set 0 0
  search (4 * risks.size + 2) risks distance (Set.empty.insert 0)

def main(): {IO, Fail} () :=
  let cave := parseCave IO.readAll()
  IO.print "Part 1: ${cave.risks.lowestRisk}"
  IO.print "Part 2: ${cave.tiled.lowestRisk}"
