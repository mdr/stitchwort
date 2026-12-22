-- 2020 day 15 written as bench/compare/lean/Compare/MemoryGame.lean is: a loop
-- over the turn, the last number and the array, with no `Game` record and no
-- borrowed helper. Same input, argument and answers as `Aoc.Year2020.Day15.main`.
-- (SW-7470: what the record costs in the memory-game benchmark.)
import Std (Array, Fail, IO, List, Nat, Option, Text)

def play: (left: Nat) → (count: Nat) → (starting: Array Nat) → (turn: Nat) → (last: Nat) → (lastSeen: Array Nat) → Nat
  | Zero, count, starting, turn, last, lastSeen => last
  | Succ left, count, starting, turn, last, lastSeen =>
    let before := lastSeen.getOr last 0
    let next :=
      if turn < count then starting.getOr turn 0
      else if before == 0 then 0
      else turn - before
    play left count starting (turn + 1) next (lastSeen.set last turn)

def largest: List Nat → Nat → Nat
  | [], most => most
  | [number, ..rest], most => largest rest (if most < number then number else most)

def numberSpoken (starting: List Nat) (turn: Nat): Nat :=
  let numbers := Array.fromList starting
  let room := turn + largest starting 0 + 1
  play (turn - 1) starting.length numbers 1 (numbers.getOr 0 0) (Array.replicate room 0)

def number: List Char → Nat → List Nat
  | [], value => [value]
  | [',', ..rest], value => [value, ..number rest 0]
  | [char, ..rest], value => if char.toNat < 48 then number rest value else number rest (value * 10 + (char.toNat - 48))

def main(): {IO, Fail} () :=
  let turns := match IO.args() with
    | [text] => Fail.need text.toNat "a number of turns"
    | _ => 30000000
  let starting := number IO.readAll().toList 0
  IO.print "Part 1: ${numberSpoken starting 2020}"
  IO.print "Part 2: ${numberSpoken starting turns}"
