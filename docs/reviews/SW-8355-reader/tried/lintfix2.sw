-- The lint's fix in a proof's own condition, and one whose fact is used as the test.
import Std (Bool, Eq, List, Nat, Set)

def f (n: Nat) (s: List Nat): Nat := if s.contains n then 1 else 2

theorem isIn ∀ (n: Nat) (s: List Nat) (h: f n s = 1): n ∈ s := if s.contains n then byFacts else cases

def both (n: Nat) (s: Set Nat) (use: s.contains n = True → Nat): Nat := if s.contains n && n <= 5 then 1 else 2

def ladder: Nat → List Nat
  | 0 => [0]
  | Succ k => if (ladder k).toSet.contains k then [Succ k, k] else [k]

theorem top: (ladder 14).length ≤ 2 := byComputing
