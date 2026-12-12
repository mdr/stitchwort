-- expect-error: E-PARSE
-- Inside brackets an `if` needs its `else`: only a block's line may leave it
-- out (docs/proposals/early-exit.md §5.1).
import Std (Bool, Nat)

def arg (b: Bool): Nat :=
  let y := Nat.succ (if b then 1)
  y
