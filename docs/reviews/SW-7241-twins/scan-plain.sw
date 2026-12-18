-- SW-7241 hand-written plain twin of `Aoc.Year2024.Day03.main` (the `scan`
-- benchmark), with the algorithm of the Lean program
-- (bench/compare/lean/Compare/Scan.lean): at each position try "mul(",
-- then "do()", then "don't()", else step one character. Plain functions
-- over a list of characters, fuel for termination, no abilities in the
-- parser. The counterpart of SW-7238's expressions-pure.sw.
--
--   $ stitchwort run --native scan-plain.sw < INPUT

namespace Probe

import Std (Bool, Char, Fail, IO, List, Nat, Option, Text)

type Instruction = | Mul (left: Nat) (right: Nat) | Do | Dont

def Instruction.result: Instruction → Nat
  | Mul left right => left * right
  | Do | Dont => 0

type Tally = { enabled: Bool, total: Nat }

def Tally.step (tally: Tally): Instruction → Tally
  | Mul left right => if tally.enabled then { tally | total = tally.total + left * right } else tally
  | Do => { tally | enabled = True }
  | Dont => { tally | enabled = False }

-- The rest of `chars` after `prefix`, if it starts with it.
def after: (prefix: List Char) → (chars: List Char) → Option (List Char)
  | [], chars => Some chars
  | [wanted, ..more], [char, ..rest] => if wanted == char then after more rest else None
  | [_, .._], [] => None

-- Up to `left` more digits onto `value`.
def digits (left value: Nat) (read: Bool) (chars: List Char): Option (Nat, List Char) := match left, chars with
  | Succ fewer, [char, ..rest] =>
    match Char.digitValue char with
      | Some digit => digits fewer (value * 10 + digit) True rest
      | None => if read then Some (value, chars) else None
  | _, _ => if read then Some (value, chars) else None

def shortNumber (chars: List Char): Option (Nat, List Char) := digits 3 0 False chars

def mulAt (chars: List Char): Option (Instruction, List Char) := match after ['m', 'u', 'l', '('] chars with
  | None => None
  | Some afterOpening =>
    match shortNumber afterOpening with
      | None => None
      | Some (left, afterLeft) =>
        match after [','] afterLeft with
          | None => None
          | Some afterComma =>
            match shortNumber afterComma with
              | None => None
              | Some (right, afterRight) =>
                match after [')'] afterRight with
                  | Some rest => Some (Mul left right, rest)
                  | None => None

def instructionAt (chars: List Char): Option (Instruction, List Char) := match mulAt chars with
  | Some found => Some found
  | None =>
    match after ['d', 'o', '(', ')'] chars with
      | Some rest => Some (Do, rest)
      | None =>
        match after ['d', 'o', 'n', '\'', 't', '(', ')'] chars with
          | Some rest => Some (Dont, rest)
          | None => None

def scan (fuel: Nat) (found: List Instruction) (chars: List Char): List Instruction := match fuel, chars with
  | Succ more, [_, ..rest] =>
    match instructionAt chars with
      | Some (instruction, afterIt) => scan more [instruction, ..found] afterIt
      | None => scan more found rest
  | _, _ => found.reverse

def main(): {IO, Fail} () :=
  let chars := IO.readAll().toList
  let instructions := scan (chars.length + 1) [] chars
  IO.print "Part 1: ${instructions.sumBy .result}"
  IO.print "Part 2: ${instructions.foldLeft { enabled = True, total = 0 } Tally.step |> .total}"
