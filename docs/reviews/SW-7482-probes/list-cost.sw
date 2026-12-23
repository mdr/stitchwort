-- What an intermediate list costs, in instructions an element (SW-7487). Each variant runs
-- 20 times over a list of a million numbers; `list-cost.sh` takes each from its fused twin.
import Std (Fail, IO, List, Map, Nat, Option, Text)

def step (x: Nat): Nat := x * 3 + 1

def isEven (x: Nat): Bool := x % 2 == 0

def total: List Nat → Nat → Nat
  | [], sum => sum
  | [x, ..rest], sum => total rest (sum + x)

def totalStepped: List Nat → Nat → Nat
  | [], sum => sum
  | [x, ..rest], sum => totalStepped rest (sum + step x)

def run (variant: Text) (xs: List Nat) (table: Map Nat Nat): Nat := match variant with
  | "walk" => xs.foldLeft 0 (sum x => sum + x)
  | "sumBy" => xs.sumBy step
  | "map-sum" => xs.map step |> .sum
  | "map-map-sum" => xs.map step |> .map step |> .sum
  | "map-map-fused" => xs.sumBy (x => step (step x))
  | "filter-sum" => xs.filter isEven |> .sum
  | "filter-fused" => xs.foldLeft 0 (sum x => if isEven x then sum + x else sum)
  | "own" => total (xs.map step) 0
  | "own-fused" => totalStepped xs 0
  | "fresh-map-sum" => (0 ..< 1000000).map step |> .sum
  | "fresh-fused" => (0 ..< 1000000).sumBy step
  | "tolist-fold" => table.toList.foldLeft 0 (sum entry => sum + entry.snd)
  | "map-fold" => table.foldLeft 0 (sum key value => sum + value)
  | _ => 0

def repeat (variant: Text) (xs: List Nat) (table: Map Nat Nat): (left: Nat) → (sum: Nat) → Nat
  | Zero, sum => sum
  | Succ left, sum => repeat variant xs table left (sum + run variant xs table)

def main(): {IO, Fail} () :=
  let xs := 0 ..< 1000000
  let table := (0 ..< 1000000).map (key => (key, key)) |> .toMap
  match IO.args() with
    | [variant] => IO.print "${repeat variant xs table 20 0}"
    | _ => IO.print "a variant's name"
