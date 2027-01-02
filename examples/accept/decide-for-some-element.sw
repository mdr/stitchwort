-- `∃ (x ∈ xs) => P` over a list is decided where `P` is, by testing the
-- elements up to the first that passes (SW-9451).
import Std (List, Char, Nat, Bool, Text, byDecision)

theorem spaced: ∃ (c ∈ "every stone".toList) => c.isWhitespace := byDecision

theorem above: ∃ (n ∈ [1, 2, 7]) => n > 5 := byDecision

theorem noneAbove: ¬(∃ (n ∈ [1, 2, 7]) => n > 9) := byDecision

def small (xs: List Nat): Nat := if ∃ (x ∈ xs) => x < 10 then 1 else 0

def anySmall (xs: List Nat): Bool := ∃ (x ∈ xs) => x < 10

def smallIn (xs: List Nat) (found: ∃ (x ∈ xs) => x < 10): Nat := xs.length

def proved (xs: List Nat): Nat := if h: (∃ (x ∈ xs) => x < 10) then smallIn xs h else 0

def allBelowSome (xs ys: List Nat): Bool := ∀ (x ∈ xs) => ∃ (y ∈ ys) => x < y

test "one that passes is enough" := small [10, 9] == 1 ∧ small [10, 11] == 0 ∧ anySmall [3] ∧ ¬(anySmall [])

test "its proof is used" := proved [12, 4] == 2 ∧ proved [12] == 0

test "one inside the other" := allBelowSome [1, 2] [0, 3] ∧ ¬(allBelowSome [1, 4] [0, 3])
