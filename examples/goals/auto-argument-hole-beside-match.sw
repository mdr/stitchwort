-- A `?` as an `[auto]` argument shows its goal in a declaration whose `match`
-- is lifted to a helper, as it does in one without.
import Std (Nat)

def apartFromFive (n: Nat) [auto ok: n ≠ 5]: Nat := n

def withDraft (k: Nat) (hk: k ≠ 5): Nat :=
  (match k with
    | 0 => 1
    | j => j)
    + apartFromFive ?

-- The same hole in an arm of a body's own `match`.
def inArm (k: Nat) (hk: k ≠ 5): Nat := match k with
  | 3 => apartFromFive ?
  | j => j
