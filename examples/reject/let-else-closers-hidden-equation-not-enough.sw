-- expect-error: E-ARITHMETIC
-- match-refinement.md R2: below `let Succ _ := xs.length else …`,
-- `arithmetic` has the equation `xs.length = Succ _`, and nothing more. A
-- goal the equation doesn't give is still an error, the same one as
-- without the equation.
import Std (Fail, List)

def needsTwo (xs: List Nat) (long: 2 ≤ xs.length): Nat := xs.length

def viaLetElse (xs: List Nat): {Fail} Nat :=
  let Succ _ := xs.length else Fail.fail "empty"
  needsTwo xs arithmetic
