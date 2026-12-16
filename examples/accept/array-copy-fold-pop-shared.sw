-- expect-warning: W-ARRAY-COPY
-- The pop loop of `array-copy-fold-pop.sw`, but `pushed` is read again
-- after the loop: the first `pop` copies it, since `pushed` still holds it
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, List, Nat, Option)

def drainSumKept (n: Nat): Nat :=
  let pushed := (List.range 0 n).foldLeft (Array.empty: Array Nat) Array.push
  let drain := (List.range 0 n).foldLeft (pushed, 0) (state i =>
    match state with
      | (array, total) =>
        match array.pop with
          | Some (rest, x) => (rest, total + x)
          | None => (Array.empty, total))
  drain.snd + pushed.size
