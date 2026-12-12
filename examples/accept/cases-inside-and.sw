-- `cases` reads the facts inside a hypothesis `A ∧ B` as it reads a
-- hypothesis of its own (SW-6696; docs/proposals/cases-closing.md §4.1, step
-- 1): a side that equates different constructors closes the case, and a
-- side `A ∨ B` is split, so that in `variableInsideAnd` each case's `d = Down`
-- or `d = Left` puts its constructor in place of `d` and the other side
-- becomes a clash. The conjunction needs no `match held with | (first,
-- second) => …` first.
import Std (Nat)

type Dir = | Up | Down | Left | Right

theorem orInsideAnd ∀ (held: (Up = Up ∨ Up = Down) ∧ (Right = Up ∨ Right = Down)): Void := cases

theorem clashInsideAnd ∀ (n: Nat) (held: (Up = Up ∨ Up = Down) ∧ Right = Up): n = 5 := cases

theorem variableInsideAnd ∀ (d: Dir) (held: d = Up ∧ (d = Down ∨ d = Left)): Void := cases
