-- An unknown that only calls ignoring it say anything of keeps every value they
-- suggest, and takes the newest of the right type (SW-8755). In `use`, the
-- first equation suggests `True` for `x`, since `ignores a x 3` computes to
-- `True` whatever `x` is. The second tries `outer`'s arguments, and `wrap 3`
-- suggests `5` before `1` meets `2` and the try fails. The last argument then
-- says that `a` is `Bool`; only the newest was kept, and `5` was refused as not
-- a `Bool`. `fallback-of-the-type-found-later.sw` is the same with a `Nat`.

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

theorem explicit: 1 = 1 := chain Bool True known True

theorem use: 1 = 1 := chain _ _ known True
