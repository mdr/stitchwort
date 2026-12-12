-- expect-warning: W-NO-EFFECT
-- An `if` line whose branch performs nothing does nothing: it doesn't end
-- the block, so the lines below run either way (docs/proposals/early-exit.md
-- §5.6).
import Std (Bool, IO)

def finish (done: Bool): {IO} () :=
  if done then ()
  IO.print "more"

-- The trial against `Empty` may not solve an unknown made before it: `x`'s
-- type isn't known when the line is read, so the line is a step (doing
-- nothing), `x` is a `()`, and `f ()` checks. Read as a check, `x` would be
-- an `Empty`.
def outer: {IO} () :=
  let f := x =>
    if True then x
    IO.print "after"
  f ()
