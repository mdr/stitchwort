-- An unknown made in a branch of a `match` can have a type about a variable the
-- branch brings (SW-8755). In `inBranch` the `_` for `x` is a `Tagged k`. The
-- branch has replaced `pair`, so an unknown there is applied to fewer variables
-- than its context has, and `k` is past their number: reading its type back at
-- that number, to keep it with the value `Tag 5` that `wrap` suggests, was an
-- internal error. In `twoInBranch` there are two values to choose from, of two
-- such types.

type Tagged (n: Nat): Type = | Tag (x: Nat)

def ignores (a: Type) (x: a) (n: Nat): Bool := match n with
  | Zero => True
  | Succ _ => True

def wrap (k n: Nat): Bool := match n with
  | Zero => ignores (Tagged k) (Tag 5) 0
  | Succ m => ignores (Tagged k) (Tag 5) (Succ m)

theorem known ∀ (k: Nat): wrap k 3 = True := byComputing

theorem fromIgnored ∀ (a: Type) (x: a) (h: ignores a x 3 = True): 1 = 1 := byComputing

theorem inBranch ∀ (pair: (Nat, Nat)): 1 = 1 := match pair with | (_, k) => fromIgnored _ _ (known k)

def outer (x: Bool) (z: Nat): Bool := match z with
  | Zero => True
  | Succ _ => True

theorem knownBoth ∀ (j k: Nat): wrap k 3 = True ∧ outer (wrap j 3) 2 = True := Both byComputing byComputing

theorem chain ∀ (a: Type) (x: a) (h: ignores a x 3 = True ∧ outer (ignores a x 3) 1 = True) (y: a): 1 = 1 := byComputing

theorem twoInBranch ∀ (pair: (Nat, Nat)): 1 = 1 ∧ 1 = 1 := match pair with
  | (j, k) => Both (chain _ _ (knownBoth j k) (Tag 0: Tagged j)) (chain _ _ (knownBoth j k) (Tag 0: Tagged k))
