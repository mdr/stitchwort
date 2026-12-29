-- A `match` that is a definition's whole body and is on a parameter that its
-- signature binds by itself, the `n` of `Vec a n`, gives the definition its
-- equations and its `f.induct`, as one on a written parameter does (SW-9106).
import Std (Nat, Vec)

def size (xs: Vec a n): Nat := match n with
  | Zero => 0
  | Succ m => m + 1

theorem sizeEmpty ∀ [a: Type] (xs: Vec a 0): size xs = 0 := size.eq1 xs
theorem sizeMore ∀ [a: Type] [m: Nat] (xs: Vec a (Succ m)): size xs = m + 1 := size.eq2 m xs

-- Beside a written one, and recursive.
def countDown (xs: Vec a n) (k: Nat): Nat := match n, k with
  | Zero, k => k
  | Succ _, 0 => 0
  | Succ _, Succ k => countDown xs k

theorem countDownFits ∀ [a: Type] [n: Nat] (xs: Vec a n) (k: Nat): countDown xs k ≤ k :=
  match induct (countDown xs k) with
    | eq1 xs k => arithmetic
    | eq2 n xs => arithmetic
    | eq3 n xs k ih => arithmetic

-- A declared name in the signature isn't a parameter.
def limit: Nat := 3
def last (_xs: Vec Nat limit): Nat := match limit with
  | Zero => 0
  | Succ m => m

theorem lastIs ∀ (xs: Vec Nat limit): last xs = 2 := byComputing
