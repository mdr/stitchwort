-- A `foldLeft` whose accumulator is a pair, taken apart in the callback and
-- its array popped, gets no `W-ARRAY-COPY`: the array matched out of
-- `Some (rest, x)` is unshared when the popped value is, so each step
-- returns an unshared pair, whichever arm runs. The array built by folding
-- `Array.push` over a list is unshared too (docs/codes/W-ARRAY-COPY.md; the
-- start shared is in `array-copy-fold-pop-shared.sw`).
import Std (Array, List, Nat, Option)

def drainSum (n: Nat): Nat :=
  let pushed := (List.range 0 n).foldLeft (Array.empty: Array Nat) Array.push
  let drain := (List.range 0 n).foldLeft (pushed, 0) (state i =>
    match state with
      | (array, total) =>
        match array.pop with
          | Some (rest, x) => (rest, total + x)
          | None => (Array.empty, total))
  drain.snd
