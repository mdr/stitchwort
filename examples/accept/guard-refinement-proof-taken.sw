-- A guard whose condition is written in a proof in the goal: `same n`, a
-- proof of `p n = p n`, is `weight`'s argument, so generalising `p n`
-- leaves it the wrong type. As a `match` on `p n` does, the guard takes
-- the proof out as a variable (D4085,
-- docs/proposals/match-generalise-proofs.md), and `weight`'s `match`
-- computes in each arm. Tried once the unrefined split has failed, so a
-- proof that checks unrefined keeps its term.
-- reject/guard-refinement-data-not-taken.sw has data in the proof's place.
def weight (b: Bool) (same: b = b): Nat := match b with
  | True => 1
  | False => 2

theorem weightPositive ∀ (p: Nat → Bool) (same: ∀ (k: Nat) => p k = p k) (n: Nat): 1 <= weight (p n) (same n) :=
  match n with
    | n if p n => byComputing
    | n => byComputing
