-- expect-error: E-AUTO-STUCK
-- `Fail.ensure` returns `()`, so this `if` line is a step: the lines below
-- don't know the index is in range, which `getLt` needs, and the error
-- points at the line (docs/proposals/early-exit.md §5.6).
import Std (Fail, List, Nat)

def at (xs: List Nat) (i: Nat): {Fail} Nat :=
  if i >= xs.length then Fail.ensure False "off the end"
  xs.getLt i
