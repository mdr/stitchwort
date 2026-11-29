--| Day 2 as the puzzle states it: a box ID "contains exactly two of any
--| letter" or "exactly three of any letter" (part 1), and two IDs that
--| "differ by exactly one character at the same position in both strings",
--| with "the letters which are common between the two correct box IDs"
--| (part 2). The proofs (Proofs/) show `BoxId.hasLetterTimes` decides the
--| first, and that `solvePart2` finds such a pair's common letters exactly
--| when there is one.

namespace Aoc.Year2018.Day02.Spec
import Aoc.Year2018.Day02 (..)
import Std (Char, List, Text)

--| Some letter occurs exactly `times` times in the ID.
def HasLetterTimes (boxId: BoxId) (times: Nat): Prop :=
  ∃ (letter: Char) => boxId.letters.toList.count (== letter) = times

--| How many positions two IDs differ at, comparing letter by letter (the
--| Hamming distance, for IDs of the same length).
def BoxId.hammingDistance (boxId other: BoxId): Nat :=
  List.zip boxId.letters.toList other.letters.toList |> .count (pair => pair.fst != pair.snd)

--| Two IDs are close: the same length, and different at exactly one position.
def Close (a b: BoxId): Prop := a.letters.length = b.letters.length ∧ a.hammingDistance b = 1

--| The letters two IDs have in common, position by position, in order.
def commonLetters (a b: BoxId): Text :=
  List.zip a.letters.toList b.letters.toList |> .filter (pair => pair.fst == pair.snd) |> .map .fst |> Text.fromList
