-- expect-error: E-MATCH-MOTIVE
-- The same variable can't be two scrutinees where the goal mentions it: the
-- two would be refined apart. Where nothing does, it can
-- (accept/match-overlapping.sw).
theorem twice ∀ (n: Nat): 0 + n = n := match n, n with
  | Zero, _ => byComputing
  | Succ k, _ => byComputing
