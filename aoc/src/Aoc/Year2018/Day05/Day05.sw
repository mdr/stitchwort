--| Advent of Code 2018, day 5: Alchemical Reduction. The input is one long
--| polymer, a line of letters; each letter is a unit, its case its polarity.
--|
--|   $ stitchwort run Aoc.Year2018.Day05.main < inputs/2018/day05.txt
--|
--| The tests are in `Aoc.Year2018.Day05.Tests` (Tests/).

namespace Aoc.Year2018.Day05
import Std (Char, Fail, IO, List, Text)

def main(): {IO, Fail} () :=
  let polymer := IO.readAll() |> parsePolymer
  IO.print "Part 1: ${solvePart1 polymer}"
  IO.print "Part 2: ${solvePart2 polymer |> .orFail "the polymer is empty"}"

--| A unit's polarity, which the input writes as the letter's case.
type Polarity = | Lower | Upper

--| One unit of a polymer: its type, written as a lowercase letter, and its
--| polarity. (`type` is a keyword, so the field is `kind`.)
type Unit = { kind: Char, polarity: Polarity }

--| A polymer, its units in order.
type Polymer = List Unit

--| The puzzle input: one line of letters, `dabAcCaCBAcCcaDA`.
def parsePolymer (input: Text): {Fail} Polymer := input.trim.chars.map Unit.fromLetter

--| The unit a letter writes: `r` is type `r` with lower polarity, `R` the same
--| type with upper.
def Unit.fromLetter (letter: Char): {Fail} Unit :=
  if letter.isAsciiLowercase then { kind = letter, polarity = Lower }
  else if letter.isAsciiUppercase then { kind = letter.toAsciiLower, polarity = Upper }
  else Fail.fail "a polymer is letters only, not '${letter}'"

--| Whether two units react: the same type, with opposite polarity.
def Unit.reactsWith (unit other: Unit): Bool := unit.kind == other.kind && unit.polarity != other.polarity

--| The polymer left once every reaction has happened. The tail is reacted
--| first, so it has no reacting pair left; the head can then only react with
--| the tail's first unit, and if it does, both go and the rest needs nothing
--| more. A collapse can expose the unit before to a new neighbour, which that
--| unit's own call checks.
def react: (polymer: Polymer) → Polymer
  | [] => []
  | [unit, ..rest] =>
    match react rest with
      | [next, ..remaining] if unit.reactsWith next => remaining
      | reacted => [unit, ..reacted]

--| How many units remain after the polymer fully reacts.
def solvePart1 (polymer: Polymer): Nat := react polymer |> .length

--| The shortest polymer left after taking out every unit of one type, of
--| either polarity, and fully reacting the rest. Tries each type the polymer
--| has; `None` if it has none.
--|
--| It reacts the whole polymer once first. Taking a type out keeps every
--| reaction a reaction (or makes it nothing, if the pair was of that type), so
--| the polymer with the type taken out reaches the reacted one with it taken
--| out, and both react to the same polymer. The reacted polymer is much
--| shorter, so each of the reactions after it is quicker.
def solvePart2 (polymer: Polymer): Option Nat :=
  let reacted := react polymer
  polymer.map .kind |> .unique |> .map (kind => reacted.withoutType kind |> react |> .length) |> .minimum

--| The polymer with every unit of type `kind` taken out, of either polarity.
def Polymer.withoutType (polymer: Polymer) (kind: Char): Polymer := polymer.filter (.kind != kind)
