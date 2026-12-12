-- expect-error: E-PARSE
-- The value of a `let … else` can't end in an `if` without brackets: its
-- own `else` would read as the `let`'s (docs/proposals/early-exit.md §6).
import Std (Nat, Option)

def pick (c: Bool) (a b: Option Nat): Nat :=
  let Some v := if c then a else b else 0
  v
