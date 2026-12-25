import Std (Char, List, Nat)
def vowel (l: Char): Nat := if l ∈ ['a', 'b', 'c'] then 1 else 0
theorem vowelLe ∀ (l: Char): vowel l ≤ 1 := if l ∈ ['a', 'b', 'c'] then cases else cases
