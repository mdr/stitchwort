-- expect-error: E-REFL
-- The proof in the `match`'s expression is checked as anywhere else: taking 7
-- leaves an 8 (SW-8962).
import Std (Bag, Nat)

def keep (n: Nat) (h: [7, 8].toBag.take 7 = (Bag.empty: Bag Nat)): Nat := n

def before (n: Nat): Nat := match keep n byComputing with
  | 0 => 1
  | Succ j => j
