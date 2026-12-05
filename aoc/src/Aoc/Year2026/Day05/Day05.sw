namespace Aoc.Year2026.Day05
import Std (Fail, IO, List, Nat, Parse, Set, Text)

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

def parseButtons (input: Text): {Fail} List Button := Parse.all input.trim (() => Parse.sepBy button Parse.spaces)

def button(): {Parse Char} Button := Parse.between "[" "]" (() =>
  Parse.oneOf [
    () => Parse.pick [("oct", Octal), ("bksp", Backspace)],
    () => Times (Parse.char '*'; Parse.nat()),
    () => DivideBy (Parse.char '/'; Parse.nat()),
    () =>
      let digits := Parse.nat()
      match Parse.optional (() => (Parse.text "->"; Parse.nat())) with
        | Some replacement => Replace digits replacement
        | None => Append digits
  ])

def Button.press (button: Button) (value: Nat): Nat := match button with
  | Append digits => value * Nat.pow 10 digits.digits.length + digits
  | Times factor => value * factor
  | DivideBy divisor => value / divisor
  | Replace pattern replacement => value.digits.replace pattern.digits replacement.digits |> .toList |> Nat.fromDigits
  | Octal => octal value
  | Backspace => value / 10

--| `n`'s octal digits reinterpreted as decimal.
def octal (n: Nat): Nat
    decreasing n
:=
  if n < 8 then n else octal (n / 8) * 10 + n % 8

def reachable (buttons: List Button) (value: Nat): (presses: Nat) → List Nat
  | 0 => [value]
  | Succ fewer => [value, ..buttons.flatMap (button => reachable buttons (button.press value) fewer)]

def solvePart1 (buttons: List Button): Nat := reachable buttons (value := 0) (presses := 3) |> .unique |> .sum

def Button.pressOnScreen (button: Button) (value: Nat): Nat :=
  let pressed := button.press value
  if pressed < 10000 then pressed else value

--| Fails after `rounds` rounds that each find a new value.
def explore (buttons: List Button) (known frontier: Set Nat): (rounds: Nat) → {Fail} Set Nat
  | Zero => Fail.fail "the search didn't finish"
  | Succ rounds =>
    if frontier.isEmpty then known
    else
      let fresh := frontier.toList.flatMap (value => buttons.map (.pressOnScreen value)) |> .toSet |> .difference known
      explore buttons (known.union fresh) fresh rounds

def solvePart2 (buttons: List Button): {Fail} Nat :=
  let start := Set.singleton 0
  explore buttons (known := start) (frontier := start) (rounds := 10001) |> .toList |> .sum
