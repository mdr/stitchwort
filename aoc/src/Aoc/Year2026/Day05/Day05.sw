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

--| How many values the four-digit screen can show.
def screenValues: Nat := 10000

--| A press that would show too many digits does nothing, so it finds nothing new.
def fresh (buttons: List Button) (known frontier: Set Nat): Set Nat :=
  frontier.flatMap (value => buttons.map (.press value)) |> .filter (< screenValues) |> .difference known

def unseen (known: Set Nat): Nat := (0 ..< screenValues).count (value => value ∉ known)

def explore (buttons: List Button) (known frontier: Set Nat): Set Nat
    decreasing unseen known
:=
  let found := fresh buttons known frontier
  match first: found.min with
    | None => known
    | Some value =>
      explore buttons (known.union found) found [decreasing := unseenShrinks buttons known frontier value first]

def solvePart2 (buttons: List Button): Nat :=
  let start := Set.singleton 0
  explore buttons (known := start) (frontier := start) |> .sum

theorem unseenShrinks ∀ (buttons: List Button) (known frontier: Set Nat) (value: Nat)
    (first: (fresh buttons known frontier).min = Some value):
    unseen (known.union (fresh buttons known frontier)) < unseen known :=
  let found := fresh buttons known frontier
  let candidates := frontier.flatMap (value => buttons.map (.press value))
  let isFound := Set.containsMin found value first
  let (onScreen, new) := (Set.containsDifferenceIff (candidates.filter (< screenValues)) value known).forward isFound
  let (_, small) := (Set.containsFilterIff candidates value (< screenValues)).forward onScreen
  List.countLtMem
    (0 ..< screenValues)
    (other => other ∉ known.union found)
    (other => other ∉ known)
    (other _ notAfter =>
      match before: known.contains other with
        | True =>
          let after: other ∈ known.union found := Set.containsUnionLeft known found other before
          rewrite after at notAfter then cases
        | False => byComputing)
    value
    ((List.memRange value 0 screenValues).backward (arithmetic, arithmetic [small]))
    (rewrite new)
    (rewrite Set.containsUnionRight known found value isFound)
