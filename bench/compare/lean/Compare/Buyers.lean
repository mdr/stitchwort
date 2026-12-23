import Std.Data.Iterators
import Std.Data.TreeMap

-- Advent of Code 2024, day 22, ported from `aoc/src/Aoc/Year2024/Day22.sw`:
-- each buyer's secret number is stepped 2000 times; part 1 adds up the last
-- ones, part 2 finds the four price changes that earn the most when every buyer
-- sells at its first occurrence.
--
-- Idioms: `Nat.repeat` and `Std.Iter.repeat` with `take`, `map` and `toList`
-- (lean-lang.org/doc/reference/latest/, "Iterators"); an ordered `Std.TreeMap`
-- keyed by a structure that derives `Ord`, with `insertIfNew` and `mergeWith`
-- ("Maps and Sets"). Lean's library has no `List.tails`, so the walk over every
-- window of five prices is a recursion that matches the list's head.

def modulus : Nat := 16777216

def nextSecret (secret : Nat) : Nat :=
  let first := (secret * 64 % modulus) ^^^ (secret % modulus)
  let second := (first / 32) ^^^ first
  (second * 2048 % modulus) ^^^ second

def solvePart1 (buyers : List Nat) : Nat :=
  buyers.foldl (fun total buyer => total + Nat.repeat nextSecret 2000 buyer) 0

structure Changes where
  first : Int
  second : Int
  third : Int
  fourth : Int
  deriving Ord

abbrev Totals := Std.TreeMap Changes Nat

def change (before after : Nat) : Int := Int.ofNat after - Int.ofNat before

def prices (count buyer : Nat) : List Nat :=
  ((Std.Iter.repeat nextSecret buyer).take (count + 1) |>.map (· % 10)).toList

/-- Each sequence of changes in `prices`, with the price at its first occurrence. -/
def firstSales : List Nat → Totals → Totals
  | a :: rest@(b :: c :: d :: e :: _), found =>
    firstSales rest (found.insertIfNew ⟨change a b, change b c, change c d, change d e⟩ e)
  | _, found => found

def bananasBySequence (count : Nat) (buyers : List Nat) : Totals :=
  buyers.foldl (fun totals buyer =>
    totals.mergeWith (fun _ x y => x + y) (firstSales (prices count buyer) {})) {}

def solvePart2 (buyers : List Nat) : Nat :=
  (bananasBySequence 2000 buyers).values.foldl max 0

def main : IO Unit := do
  let stdin ← IO.getStdin
  let buyers := (← stdin.readToEnd).splitOn "\n" |>.filter (· ≠ "") |>.map String.toNat!
  IO.println s!"Part 1: {solvePart1 buyers}"
  IO.println s!"Part 2: {solvePart2 buyers}"
