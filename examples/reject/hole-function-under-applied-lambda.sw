-- expect-error: E-TYPE-MISMATCH
-- A function left as `_` under a lambda that is then applied to another
-- variable: `_` is written with `t` in scope and its type mentions `t`,
-- but where it is compared `t` has become `w`. What is known of its type
-- no longer says which variable that is, so nothing is read off the other
-- side (it would be `b y => pick b y n`, with `y: w` used as a `b`), and
-- it isn't worked out (SW-5770).

def pick (b: Type) (y: b) (n: Nat): Nat := match n with
  | Zero => 0
  | Succ k => pick b y k

theorem lem ∀ (a: Type) (f: (b: Type) → a → Nat) (x: a): f a x = f a x := byComputing

theorem foo ∀ (b: Type → Prop) (f: ∀ (x: Type) => b x): ∀ (u w: Type) => b w := u w => f w

theorem bad ∀ (n: Nat): ∀ (u w: Type) (x: w) => pick w x n = pick w x n := foo _ (t => (x: t) => lem t _ x)
