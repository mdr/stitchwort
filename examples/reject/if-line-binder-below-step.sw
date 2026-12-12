-- expect-error: E-UNKNOWN-NAME
-- Below a step the lines run whether or not the condition held, so the
-- binder of `if h: …` isn't in scope there; the note says why
-- (docs/proposals/early-exit.md §5.3, §5.6).
import Std (IO, Nat)

def report (n: Nat): {IO} Nat :=
  if h: n = 0 then IO.print "zero"
  let known: n = 0 := h
  n
