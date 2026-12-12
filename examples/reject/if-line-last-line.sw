-- expect-error: E-PARSE
-- An `if` with no `else` as a block's last line is a parse error: the form
-- without `else` is a line with lines after it (docs/proposals/early-exit.md
-- §5.1).
import Std (Bool, Nat)

def last (b: Bool): Nat :=
  let x := 1
  if b then x
