import Std (Char, List, Nat)
def vowel (l: Char): Nat := if l ∈ ['a', 'b', 'c', 'd', 'e', 'f', 'g'] then 1 else 0
theorem vowelLe ∀ (l: Char): vowel l ≤ 1 := if l ∈ ['a', 'b', 'c', 'd', 'e', 'f', 'g'] then cases else cases
