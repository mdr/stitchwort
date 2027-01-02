-- `∀ (x ∈ xs) => P` over a list is decided where `P` is, by testing each
-- element (SW-9438).
import Std (List, Char, Nat, Bool, Text, byDecision)

theorem solid: ∀ (c ∈ "every".toList) => ¬c.isWhitespace := byDecision

theorem below: ∀ (n ∈ [1, 2, 3]) => n < 5 := byDecision

-- The premise of `Text.wordsJoin`: each is a word.
theorem readBack: (Text.join ["every", "stone"] ' ').words = ["every", "stone"] :=
  Text.wordsJoin ["every", "stone"] byDecision

def small (xs: List Nat): Nat := if ∀ (x ∈ xs) => x < 10 then 1 else 0

def allSmall (xs: List Nat): Bool := ∀ (x ∈ xs) => x < 10

def digit (n: Nat) (small: n < 10): Nat := n

def proved (xs: List Nat) (x: Nat) (member: x ∈ xs): Nat :=
  if h: (∀ (x ∈ xs) => x < 10) then digit x (h x member) else 0

test "each is tested" := small [1, 9] == 1 ∧ small [1, 10] == 0 ∧ allSmall [] ∧ ¬(allSmall [10])
