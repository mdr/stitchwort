namespace Aoc.Year2026.Day05
import Std (Fail, IO, List, Nat, Parse, Text)

def main(): {IO, Fail} () :=
  let buttons := IO.readAll() |> parseButtons
  IO.print "Part 1: ${solvePart1 buttons}"

type Button =
  | Append (digits: Nat)
  | Times (factor: Nat)
  | DividedBy (divisor: Nat)
  | Replace (pattern: Nat) (replacement: Nat)
  | Octal
  | Backspace

def parseButtons (input: Text): {Fail} List Button := Parse.all input.trim (() => Parse.sepBy button Parse.spaces)

def button(): {Parse Char} Button :=
  Parse.char '['
  let pressed := Parse.oneOf [
    () => Parse.pick [("oct", Octal), ("bksp", Backspace)],
    () => Times (Parse.char '*'; Parse.nat()),
    () => DividedBy (Parse.char '/'; Parse.nat()),
    () =>
      let digits := Parse.nat()
      match Parse.optional (() => (Parse.text "->"; Parse.nat())) with
        | Some replacement => Replace digits replacement
        | None => Append digits
  ]
  Parse.char ']'
  pressed

def Button.press (button: Button) (value: Nat): Nat := match button with
  | Append digits => value * Nat.pow 10 digits.digits.length + digits
  | Times factor => value * factor
  | DividedBy divisor => value / divisor
  | Replace pattern replacement => value.toText.splitOn pattern.toText |> .joinWith replacement.toText |> readDecimal
  | Octal => octal value
  | Backspace => value / 10

def readDecimal (text: Text): Nat := text.toList.map (.toNat - '0'.toNat) |> Nat.fromDigits

--| The decimal number whose digits are `n`'s octal digits.
def octal (n: Nat): Nat
    decreasing n
:=
  if big: Nat.leq 8 n = True then octal (n / 8) [decreasing := Nat.divLt n 8 arithmetic byComputing] * 10 + n % 8 else n

def reachable (buttons: List Button) (value: Nat): (presses: Nat) → List Nat
  | 0 => [value]
  | Succ fewer => [value, ..buttons.flatMap (button => reachable buttons (button.press value) fewer)]

def solvePart1 (buttons: List Button): Nat := reachable buttons (value := 0) (presses := 3) |> .unique |> .sum
