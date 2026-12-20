-- expect-error: E-TYPE-MISMATCH
-- A hole beside an error: the numeric literals' types are still unsolved
-- when the goal prints, and after the split on `k` the unknowns' context
-- arguments are `0` and `Succ j`: `xs` is `List _a`, not `List (_a 0)`.
import Std (List)

def f (k: Nat): Nat :=
  let xs := [1, 2, 3]
  match k with
    | Zero => ?
    | Succ j =>
      let ys := [4, 5]
      match j with
        | Zero => ?
        | Succ _ => (True: Nat)
