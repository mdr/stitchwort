-- An `∃` inside a hypothesis's `∧` is opened as one on its own is
-- (docs/proposals/cases-closing.md §4.1, step 1): `held.right` gives its
-- witness and facts, in a case that would otherwise fail.
type Dir = | Up | Down | Left | Right

theorem partClash ∀ (n: Nat) (held: n = 5 ∧ (∃ (d: Dir) => d = Up ∧ d = Down)): n = 7 := cases

theorem partReplaced ∀ (d: Dir) (h: d ≠ Left ∧ (∃ (e: Dir) => d = e ∧ e = Up)): (d == Up) = True := cases
