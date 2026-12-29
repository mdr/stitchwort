-- A `match` on a call given a proof by running sealed definitions, written in the
-- `match` or named before it (SW-8962).
import Std (Bag, Nat)

def keep (n: Nat) (h: [7].toBag.take 7 = (Bag.empty: Bag Nat)): Nat := n

def before (n: Nat): Nat := match keep n byComputing with
  | 0 => 1
  | Succ j => j

def bound (n: Nat): Nat :=
  let j := match keep n byComputing with
    | 0 => 1
    | Succ j => j
  j

theorem beforeSucc ∀ (n: Nat): before (Succ n) = n := byComputing

test "matched" := (before 0, before 5, bound 5) == (1, 4, 4)
