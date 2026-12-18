-- SW-7241 variant: Aoc.Year2024.Day03 as it is, effects and all, with
-- `findAllStarting (char => char == 'm' ∨ char == 'd')` for `findAll`.

--| Advent of Code 2024, day 3: corrupted memory with instructions like
--| `mul(44,46)` scattered through noise. Part 1 adds up the products of every
--| well-formed `mul`; part 2 also obeys `do()` and `don't()`, which turn the
--| `mul`s after them on and off.
--|
--|   $ cd aoc && stitchwort run Aoc.Year2024.Day03.main < inputs/2024/day03.txt
--|
--| The proofs are in `Aoc.Year2024.Day03.Proofs` (Proofs/) and the tests in
--| `Aoc.Year2024.Day03.Tests` (Tests/); `run` checks neither.

namespace Twin
import Std (Bool, Fail, IO, List, Nat, Parse, Text)
import Std.Parse (between, char, findAllStarting, natDigits, oneOf, pick)

def main(): {IO, Fail} () :=
  let instructions := parseInstructions IO.readAll()
  IO.print "Part 1: ${solvePart1 instructions}"
  IO.print "Part 2: ${solvePart2 instructions}"

--| An uncorrupted instruction.
type Instruction = | Mul (left: Nat) (right: Nat) | Do | Dont

--| A number of one to three digits.
def shortNumber(): {Parse Char} Nat := natDigits (atLeast := 1) (atMost := 3)

--| "mul(44,46)", "do()" or "don't()", exactly: no spaces, no other brackets.
def instruction(): {Parse Char} Instruction := oneOf [
  () => between "mul(" ")" (() => Mul shortNumber() (char ','; shortNumber())),
  () => pick [("do()", Do), ("don't()", Dont)]
]

--| Every instruction in the memory, in order; everything else is noise.
def parseInstructions (memory: Text): {Fail} List Instruction :=
  Parse.all memory (() => findAllStarting (char => char == 'm' ∨ char == 'd') instruction)

--| What a `mul` adds; `do()` and `don't()` add nothing.
def Instruction.result: Instruction → Nat
  | Mul left right => left * right
  | Do | Dont => 0

def solvePart1 (instructions: List Instruction): Nat := instructions.sumBy .result

--| Part 2's running state: whether `mul` is enabled, and the sum so far.
type Tally = { enabled: Bool, total: Nat }

--| `mul` starts enabled.
def Tally.start: Tally := { enabled = True, total = 0 }

def Tally.step (tally: Tally): Instruction → Tally
  | Mul left right => if tally.enabled then { tally | total = tally.total + left * right } else tally
  | Do => { tally | enabled = True }
  | Dont => { tally | enabled = False }

def solvePart2 (instructions: List Instruction): Nat := instructions.foldLeft Tally.start Tally.step |> .total
