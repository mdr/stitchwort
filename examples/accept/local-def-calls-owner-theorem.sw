-- A fact about a `match` that calls the definition it is in waits for that
-- definition: with the `match` a local `def`, a top-level theorem states it
-- (reject/body-match-calls-owner.sw).
def r (n: Nat): Nat := match n with
  | Zero => Zero
  | Succ k =>
    def f (m: Nat): Nat := match m with
      | Zero => Zero
      | Succ _ => r k
    f n

theorem fact ∀ (k: Nat): r.f k 0 = 0 := byComputing
