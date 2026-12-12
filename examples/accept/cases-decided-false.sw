-- A fact with no variables that its decision procedure says is false
-- closes the case (docs/proposals/cases-closing.md §4.1, step 3): the
-- proof is `Decidable.refute d byComputing held`. None of these facts is an
-- equation of different constructors, an `∨` or a part another closer
-- reads, and as goals, `¬held`, `byDecision` proves each. With a variable
-- in place of `0`, `closedCall` isn't decided
-- (reject/cases-decided-false-variable.sw).
type Dir = | Up | Down | Left | Right

theorem negatedConjunction ∀ (held: ¬((Up = Up ∨ Up = Down) ∧ Right = Right)): Void := cases

theorem textEquation ∀ (held: "ab" = "ac"): Void := cases

theorem textInsideAnd ∀ (n: Nat) (held: (Up = Up ∨ Up = Down) ∧ "ab" = "ac"): n = 5 := cases

def four (n: Nat): Nat := 4

theorem closedCall ∀ (held: ¬(Up = Up ∧ four 0 = 4)): Void := cases
