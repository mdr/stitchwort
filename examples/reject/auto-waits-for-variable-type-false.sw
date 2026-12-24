-- expect-error: E-AUTO-FALSE
-- The lambda's parameter isn't taken for the proof, so the error is about
-- the proposition, not about the list's literals (SW-8088).
namespace AutoWaitsForTypeFalse

import Std (Nat, List)

def least (n: Nat) [auto fits: n ≤ 3]: Nat := n

def wrong: List Nat := [1, 2].map (k => least 4)
