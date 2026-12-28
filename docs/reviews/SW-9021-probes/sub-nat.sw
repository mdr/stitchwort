namespace Probe

import Std (Nat, byDecision)

-- Reads "a discount never takes more than the price".
theorem discountFits ∀ (price discount: Nat): price - discount ≤ price := arithmetic

-- Reads "paying then refunding gets you back where you were".
-- Holds only because of the hypothesis; without it the statement is false and refused.
theorem refund ∀ (balance cost: Nat) (enough: cost ≤ balance): (balance - cost) + cost = balance := arithmetic

-- Reads "the gap between two readings is the same either way round": false as read, true as stated?
theorem gapZero ∀ (a b: Nat) (h: a ≤ b): a - b = 0 := arithmetic

-- Reads "the two readings are within the tolerance of each other".
-- Holds whenever `a ≤ b`, however far apart they are.
def close (a b tolerance: Nat): Prop := a - b ≤ tolerance

theorem farButClose: close 0 1000000 1 := byDecision

-- Stated properly: both ways round, or with addition.
def reallyClose (a b tolerance: Nat): Prop := a ≤ b + tolerance ∧ b ≤ a + tolerance

theorem closeIsWeaker: ¬reallyClose 0 1000000 1 := byDecision
