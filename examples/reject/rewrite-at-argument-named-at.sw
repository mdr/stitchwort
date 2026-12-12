-- expect-error: E-REWRITE-TARGET
-- A lemma's parameter names aren't in scope where it's used: here `at` after
-- the rule is the rewrite keyword, and `leaving` after it is read as a
-- hypothesis to rewrite, though it isn't one.
import Std (Nat)

theorem step (start at leaving: Nat):
    (start + at) + leaving = start + (at + leaving) :=
  Nat.addAssoc start at leaving

theorem regroup (start at: Nat): (start + at) + 0 = start + (at + 0) :=
  rewrite step start at leaving then byComputing
