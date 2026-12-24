-- A record in scope whose proof field is costly to compute doesn't stop
-- what is proved without it: `arithmetic` gives up reading it (SW-7655).
import Std (Nat, Bool, Parse)

def slow: Nat → Bool
  | 0 => True
  | Succ k => slow k

type Slow (n: Nat) = { x: Nat, ok: slow n = True }

type Small = { m: Nat, small: m ≤ 5 }

-- The hint that `q.small` needn't be listed tries without it.
theorem listed ∀ (q: Small) (s: Slow 30000000): q.m ≤ 5 := arithmetic [q.small]

def same (n: Nat): {Parse Nat} Nat := n

-- A walk tries `arithmetic` on a leaf that `x 1` closes.
theorem walked ∀ (a c: Nat) (s: Slow 30000000)
    (x: ∀ (d: Nat) => a * a + d ≤ c * c + d):
    Parse.Gives Parse.Invariant.any (() => same a) (n => n * n + 1 ≤ c * c + 1) :=
  byWalking [x 1]
