-- expect-error: E-ABILITY
-- A `let` bound to an effectful function makes the rest of the block
-- perform, in a function that can't: the effects pre-pass must not reuse
-- what it found for the rest before the binding, where `step` named
-- nothing (docs/proposals/effects-memo-across-lets.md). The other cases
-- are in accept/effects-memo-across-lets.sw.
import Std (Fail, Nat)

def next (k: Nat): {Fail} Nat := match k with
  | Zero => Fail.fail "zero"
  | Succ m => m

def boundFunction (m: Nat): Nat :=
  let step := next
  let start := m + 1
  step start
