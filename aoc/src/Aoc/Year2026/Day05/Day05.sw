namespace Aoc.Year2026.Day05
import Std (Exists, Fail, IO, List, Nat, Parse, Set, Text)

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

def findFresh (buttons: List Button) (known frontier: Set Nat): Set Nat :=
  frontier.flatMap (value => buttons.map (.press value)) |> .filter (< displayLimit) |> .difference known

def unseen (known: Set Nat): Nat := (0 ..< displayLimit).count (value => value ∉ known)

def explore (buttons: List Button) (known frontier: Set Nat): Set Nat
    decreasing unseen known
:=
  let found := findFresh buttons known frontier
  if empty: found.isEmpty then known
  else explore buttons (known.union found) found [decreasing := unseenShrinks buttons known frontier empty]

def solvePart2 (buttons: List Button): Nat :=
  let start := Set.singleton 0
  explore buttons (known := start) (frontier := start) |> .sum

theorem unseenShrinks ∀ (buttons: List Button) (known frontier: Set Nat)
    (empty: (findFresh buttons known frontier).isEmpty = False):
    unseen (known.union (findFresh buttons known frontier)) < unseen known :=
  Exists.elim (Set.memOfNotEmpty (findFresh buttons known frontier) empty) (value isFound =>
    unseenShrinksWith buttons known frontier value isFound)

theorem unseenShrinksWith ∀ (buttons: List Button) (known frontier: Set Nat) (value: Nat)
    (isFound: value ∈ findFresh buttons known frontier):
    unseen (known.union (findFresh buttons known frontier)) < unseen known :=
  let found := findFresh buttons known frontier
  let candidates := frontier.flatMap (value => buttons.map (.press value))
  let (onScreen, new) := (Set.containsDifferenceIff (candidates.filter (< displayLimit)) value known).forward isFound
  let (_, small) := (Set.containsFilterIff candidates value (< displayLimit)).forward onScreen
  List.countLtMem
    (0 ..< displayLimit)
    (other => other ∉ known.union found)
    (other => other ∉ known)
    (other _ notAfter =>
      match before: known.contains other with
        | True =>
          let after: other ∈ known.union found := Set.containsUnionLeft known found other before
          rewrite after at notAfter then cases
        | False => byComputing)
    value
    ((List.memRange value 0 displayLimit).backward (arithmetic, arithmetic [small]))
    (rewrite new)
    (rewrite Set.containsUnionRight known found value isFound)
