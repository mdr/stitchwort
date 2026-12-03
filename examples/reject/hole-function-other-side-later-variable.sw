-- expect-error: E-TYPE-MISMATCH
-- A function left as `_` and applied to `a`, against a call that also
-- mentions `x: a`, in scope after `a`: reading `a` as the argument would
-- give `b => size b x n`, with `x: a` used as a `b`, so it isn't worked out
-- (SW-5770).

def size (b: Type) (y: b) (n: Nat): Nat := match n with
  | Zero => 0
  | Succ k => size b y k

theorem sizeSelf ∀ (b: Type) (y: b) (n: Nat): size b y n = size b y n := byComputing

theorem lem ∀ (a: Type) (f: Type → Nat) (h: f a = f a): 0 = 0 := byComputing

theorem laterVar ∀ (a: Type) (x: a) (n: Nat): 0 = 0 := lem a _ (sizeSelf a x n)
