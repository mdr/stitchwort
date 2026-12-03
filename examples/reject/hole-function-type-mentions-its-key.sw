-- expect-error: E-TYPE-MISMATCH
-- A function left as `_` whose own type mentions the variable it is applied
-- to: `f: (b: Type) → a → Nat`, applied as `f a x`. Reading `a` on the other
-- side as the argument would give `b y => pick b y n`, with `y: a` used as
-- a `b`, so it isn't worked out (SW-5770).

def pick (b: Type) (y: b) (n: Nat): Nat := match n with
  | Zero => 0
  | Succ k => pick b y k

theorem pickSelf ∀ (b: Type) (y: b) (n: Nat): pick b y n = pick b y n := byComputing

theorem lem ∀ (a: Type) (f: (b: Type) → a → Nat) (x: a) (n: Nat) (h: f a x = f a x): n = n := byComputing

theorem typeMentions ∀ (a: Type) (x: a) (n: Nat): n = n := lem a _ x n (pickSelf a x n)
