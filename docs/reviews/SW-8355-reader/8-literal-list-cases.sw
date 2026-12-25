-- Finding 2 again, on a list written out: `cases` in a branch takes the fact
-- `letter ∈ [...]` apart. The vowels' proof takes 6 times longer; the twelve
-- letters' runs out of the steps `cases` is allowed (E-CASES-BUDGET).
import Std (Char, List, Nat)

def vowel (letter: Char): Nat := if letter ∈ ['a', 'e', 'i', 'o', 'u'] then 1 else 0

theorem vowelLe ∀ (letter: Char): vowel letter ≤ 1 := if letter ∈ ['a', 'e', 'i', 'o', 'u'] then cases else cases

def early (letter: Char): Nat := if letter ∈ ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l'] then 1 else 0

theorem earlyLe ∀ (letter: Char): early letter ≤ 1 :=
  if letter ∈ ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l'] then cases else cases
