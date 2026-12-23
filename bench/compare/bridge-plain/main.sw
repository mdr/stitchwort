-- 2024 day 7 with its input read as bench/compare/lean/Compare/Bridge.lean
-- reads it, by splitting lines at ':' and spaces, for the like-for-like core
-- mean (the `bridge` entry reads with `Std.Parse`, more than half its time).
-- The search and the answers are `Aoc.Year2024.Day07.main`'s.
import Std (Fail, IO, List, Nat, Option, Text)

type Equation = { testValue: Nat, numbers: List Nat }

type Operator = | Add | Multiply | Concatenate

def number (digits: Text): {Fail} Nat := Fail.need digits.toNat "not a number: ${digits}"

def parseEquation (line: Text): {Fail} Equation := match line.split ':' with
  | [testValue, rest] =>
    { testValue = number testValue, numbers = rest.split ' ' |> .filter (part => part.length != 0) |> .map number }
  | _ => Fail.fail "bad equation: ${line}"

def parseEquations (input: Text): {Fail} List Equation :=
  input.lines.filter (line => line.length != 0) |> .map parseEquation

def placeValue (number: Nat): Nat := Nat.pow 10 number.digitCount

def canMake (operators: List Operator) (first target: Nat): List Nat → Bool
  | [] => target == first
  | [last, ..earlier] => operators.any (match
    | Add => last <= target && canMake operators first (target - last) earlier
    | Multiply =>
      if last != 0 then target % last == 0 && canMake operators first (target / last) earlier
      -- Anything times 0 is 0.
      else
        target == 0
    | Concatenate =>
      let place := placeValue last
      target % place == last && canMake operators first (target / place) earlier)

def Equation.couldBeTrue (equation: Equation) (operators: List Operator): Bool := match equation.numbers with
  | [] => False
  | [first, ..rest] => canMake operators first equation.testValue rest.reverse

def calibrationResult (operators: List Operator) (equations: List Equation): Nat :=
  equations.filter (.couldBeTrue operators) |> .sumBy .testValue

def main(): {IO, Fail} () :=
  let equations := parseEquations IO.readAll()
  IO.print "Part 1: ${calibrationResult [Add, Multiply] equations}"
  IO.print "Part 2: ${calibrationResult [Add, Multiply, Concatenate] equations}"
