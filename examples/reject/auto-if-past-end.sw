-- expect-error: E-AUTO-STUCK
-- An `if` with one branch outside the range (SW-8772).
import Std (Bool, List, Nat)

def percent (n: Nat) [auto h: n ∈ 0 ..< 100]: Nat := n

def wrong (loud: Bool): Nat := percent (if loud then 180 else 5)
