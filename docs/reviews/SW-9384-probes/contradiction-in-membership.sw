-- Each hypothesis can't hold. The first is found, the second isn't.
namespace Probe

import Std (Char, List, Nat, Text, Void)

theorem number ∀ (xs: List Nat) (h: 3 ∉ [3, ..xs]): 1 = 2 := cases

theorem character ∀ (xs: List Char) (h: '<' ∉ ['<', ..xs]): 1 = 2 := cases

theorem characterByFacts ∀ (xs: List Char) (h: '<' ∉ ['<', ..xs]): 1 = 2 := byFacts

theorem byHand ∀ (xs: List Char) (h: '<' ∉ ['<', ..xs]): 1 = 2 := Void.impossible (h (Inl byComputing))
