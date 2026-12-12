-- expect-error: E-TYPE-MISMATCH
-- An `if` line does its branch and carries on, so a branch that gives a
-- value (and can return) is a type error: the value exit keeps its `else`
-- (docs/proposals/early-exit.md §5.6, §5.7).
import Std (List, Nat)

def sizeOr (xs: List Nat) (known: Nat): Nat :=
  if xs.isEmpty then known
  xs.length
