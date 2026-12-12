-- A hypothesis `∃ x => P x` gives `cases` its witness and its fact
-- (docs/proposals/cases-closing.md §4.1, step 1): the proof is
-- `Exists.elim held (d✝ fact => …)`, and the fact's sides are facts of
-- their own, so an equation with the witness on one side puts what it
-- equals in the witness's place. Only in a case that would otherwise fail.
type Dir = | Up | Down | Left | Right

theorem witnessClash ∀ (n: Nat) (held: ∃ (d: Dir) => d = Up ∧ d = Down): n = 5 := cases

theorem witnessReplaced ∀ (d: Dir) (h: ∃ (e: Dir) => d = e ∧ e = Up): (d == Up) = True := cases
