-- expect-warning: L-THEN-UNUSED
-- The `t` of a `cases then t` is tried only in a case that computing, a
-- contradiction and the hypotheses leave open. Where none is, `t` is never
-- looked at, and a misspelt name in it goes unnoticed: the lint `then-unused`
-- (a hint) says so, and its fix takes the `then` away.
import Std (Nat, Bool)

theorem impossible ∀ (b: Bool) (h: b = True) (k: b = False): b = True := cases b then nonexistentLemma b

theorem computed ∀ (b: Bool): not (not b) = b := cases b then arithmetic

theorem known ∀ (n: Nat) (h: n = 7): 1 = 1 ∧ n = 7 := (byComputing, cases then (arithmetic))
