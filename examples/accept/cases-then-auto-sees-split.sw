-- `cases then t` tries `t` at each case before splitting it. The `[auto]`
-- argument of a call in `t` is proved in the case it was made in: here
-- `on = True` is unknown before the split, so `t` at the first case fails
-- and the case splits, and `t` is tried again where the case's own
-- equation `on = True` is in scope, as it is for `cases on then t`.
import Std (Bool, Nat)

def whenOn (on: Bool) [auto h: on = True]: Nat := 0

def holdsIfOn (on: Bool) (p: Prop): Prop := match on with
  | True => p
  | False => 0 = 0

theorem onlyWhenOn ∀ (on: Bool) (n: Nat): holdsIfOn on (n ≤ n + 1) :=
  cases then (match whenOn on + 1 with | _ => arithmetic)
