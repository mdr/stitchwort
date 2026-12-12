-- expect-error: E-PARSE
-- `let p <- e` passes a missing value on, so it takes no `else`
-- (docs/proposals/early-exit.md §6).
import Std (Nat, Option)

def next (o: Option Nat): Option Nat :=
  let x <- o else 0
  Some (x + 1)
