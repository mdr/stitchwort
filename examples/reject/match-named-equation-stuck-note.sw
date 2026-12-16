-- expect-error: E-REFL
-- The `match` is named, `h: f n = …`, but the goal is about `f m`, which
-- the match didn't replace: the note says the equation is there to use
-- instead of suggesting another split on `f`.
def weight (n: Nat): Nat := match n with | 0 => 5 | Succ _ => 1

theorem other ∀ (f: Nat → Nat) (n: Nat) (m: Nat): weight (f m) = 5 :=
  match h: f n with
    | 0 => byComputing
    | Succ v => byComputing
