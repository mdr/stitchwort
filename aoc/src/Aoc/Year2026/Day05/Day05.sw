namespace Aoc.Year2026.Day05
import Std (Fail, Graph, IO, List, Nat, Parse, Text)

def main(): {IO, Fail} () :=
  let buttons := IO.readAll() |> parseButtons
  IO.print "Part 1: ${solvePart1 buttons}"
  IO.print "Part 2: ${solvePart2 buttons}"

type Button =
  | Append (digits: Nat)
  | Times (factor: Nat)
  | DivideBy (divisor: Nat)
  | Replace (pattern: Nat) (replacement: Nat)
  | Octal
  | Backspace

def parseButtons (input: Text): {Fail} List Button := Parse.all input.trim (() => Parse.sepBy parseButton Parse.spaces)

def parseButton(): {Parse Char} Button := Parse.between "[" "]" (() =>
  Parse.oneOf [parseOctal, parseBackspace, parseTimes, parseDivideBy, parseReplace, parseAppend])

def parseOctal(): {Parse Char} Button := (Parse.text "oct"; Octal)

def parseBackspace(): {Parse Char} Button := (Parse.text "bksp"; Backspace)

def parseTimes(): {Parse Char} Button := Times (Parse.char '*'; Parse.nat())

def parseDivideBy(): {Parse Char} Button := DivideBy (Parse.char '/'; Parse.nat())

def parseReplace(): {Parse Char} Button := Replace Parse.nat() (Parse.text "->"; Parse.nat())

def parseAppend(): {Parse Char} Button := Append Parse.nat()

def Button.press (button: Button) (value: Nat): Nat := match button with
  | Append digits => value * Nat.pow 10 digits.digits.length + digits
  | Times factor => value * factor
  | DivideBy divisor => value / divisor
  | Replace pattern replacement => value.digits.replace pattern.digits replacement.digits |> .toList |> Nat.fromDigits
  | Octal => reinterpretOctalAsDecimal value
  | Backspace => value / 10

def reinterpretOctalAsDecimal (n: Nat): Nat
    decreasing n
:=
  if n < 8 then n else reinterpretOctalAsDecimal (n / 8) * 10 + n % 8

def reachable (buttons: List Button) (value: Nat): (presses: Nat) → List Nat
  | 0 => [value]
  | Succ fewer => [value, ..buttons.flatMap (button => reachable buttons (button.press value) fewer)]

def solvePart1 (buttons: List Button): Nat := reachable buttons (value := 0) (presses := 3) |> .unique |> .sum

def displayLimit: Nat := 10000

def buttonGraph (buttons: List Button): Graph Nat :=
  Graph.fromEdges (value => buttons.map (button => (button.press value, 1))) (0 ..< displayLimit)

def solvePart2 (buttons: List Button): Nat := (buttonGraph buttons).reachable [0] |> .sum
