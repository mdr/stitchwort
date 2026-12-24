-- expect-error: E-PARSE
-- `at` is a variable here, the second argument of the rule; it reads as the
-- rewrite keyword with `closes` as the hypothesis, and then the comma can't
-- start another rule.
import Std (Nat)

theorem regroup (start at closes n: Nat) (h: closes = n): (start + at) + closes = start + (at + n) :=
  rewrite Nat.addAssoc start at closes, h
