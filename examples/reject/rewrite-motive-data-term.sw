-- expect-error: E-REWRITE-MOTIVE
-- Data in the goal whose type mentions what the `rewrite` replaces:
-- replacing `g n` leaves `t`, a `Tagged (g n)`, where `two` would want a
-- `Tagged x`. A proof there would be carried along the rule
-- (accept/rewrite-proof-term.sw); data never is, since the rewritten goal
-- would no longer be about it.

type Tagged: Nat → Type = | Tag (n: Nat): Tagged n

def two (m: Nat) (t: Tagged m): Bool → Nat
  | True => m
  | False => 2

theorem twoIsTwo ∀ (g: Nat → Nat) (n: Nat) (t: Tagged (g n)) (e: g n = 2): ∀ (b: Bool) => two (g n) t b = 2 :=
  rewrite e then b => match b with
    | True => byComputing
    | False => byComputing
