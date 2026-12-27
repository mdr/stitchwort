-- `fallback-from-a-failed-try.sw` with a last argument that says `a` is `Nat`:
-- of the two values suggested for `x`, `True` and then `5`, now it is `5` that
-- is of the right type (SW-8755). In `among` the unknowns have variables in
-- scope, which the types are compared under.

def ignores (a: Type) (x: a) (n: Nat): Bool := match n with
  | Zero => True
  | Succ _ => True

def wrap (n: Nat): Bool := match n with
  | Zero => ignores Nat 5 0
  | Succ k => ignores Nat 5 (Succ k)

def outer (x: Bool) (z: Nat): Bool := match z with
  | Zero => True
  | Succ _ => True

def wrapTrue (n: Nat): Bool := match n with
  | Zero => ignores Bool True 0
  | Succ k => ignores Bool True (Succ k)

theorem known: wrapTrue 3 = True ∧ outer (wrap 3) 2 = True := Both byComputing byComputing

theorem chain ∀ (a: Type) (x: a) (h: ignores a x 3 = True ∧ outer (ignores a x 3) 1 = True) (y: a): 1 = 1 := byComputing

theorem explicit: 1 = 1 := chain Nat 5 known 7

theorem use: 1 = 1 := chain _ _ known 7

theorem among ∀ (n: Nat) (b: Bool): 1 = 1 ∧ 1 = 1 := Both (chain _ _ known n) (chain _ _ known b)
