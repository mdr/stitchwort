-- expect-error: E-ARITHMETIC
-- match-refinement.md R2: a chain of `let … else` lines whose last line
-- wants every line's equation and fails even with all of them. Each line is
-- checked again with its equation, and the error is the one without them,
-- as when nothing is checked again.
import Std (Fail, List)

def needsFour (ws xs ys: List Nat) (h: 4 ≤ ws.length + xs.length + ys.length): Nat := 4

def threeLengths (ws xs ys: List Nat): {Fail} Nat :=
  let Succ _ := ws.length else Fail.fail "w"
  let Succ _ := xs.length else Fail.fail "x"
  let Succ _ := ys.length else Fail.fail "y"
  needsFour ws xs ys arithmetic
