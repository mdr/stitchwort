-- expect-error: E-DECREASING
-- `Fail.ensure` returns `()`, so this `if` line is a step: the lines below
-- don't know `rounds ≠ 0`, and the recursive call can't be shown to
-- decrease (docs/proposals/early-exit.md §5.6).
import Std (Fail, Nat)

def countdown (rounds: Nat): {Fail} Nat
    decreasing rounds
:=
  if rounds == 0 then Fail.ensure False "ran out"
  countdown (rounds - 1)
