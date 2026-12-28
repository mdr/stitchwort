namespace Probe

import Std (Nat, Int)

def balanceAfter (balance cost: Int): Nat := (balance - cost).toNat

-- Reads "the balance never goes below zero". True because `toNat` sends every
-- negative number to 0: an overdraft is silently forgiven.
theorem neverNegative ∀ (balance cost: Int): 0 ≤ balanceAfter balance cost := arithmetic

theorem overdraftIsZero: balanceAfter 5 8 = 0 := byComputing

-- A statement that converts and converts back says nothing about negatives.
theorem roundTrip ∀ (n: Nat): n.toInt.toNat = n := byComputing
