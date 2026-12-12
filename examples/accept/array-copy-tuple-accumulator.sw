-- expect-warning: W-ARRAY-COPY
-- A `foldLeft` callback with a tuple-pattern accumulator still copies where
-- the array is used again after the change (SW-6644; the same callback
-- without the later read is in `array-copy-none.sw`).
import Std (Array, List, Nat)

def tallyShared (xs: List (Nat, Nat)) (start: (Array Nat, Nat)): (Array Nat, Nat) :=
  xs.foldLeft start ((acc, count) x => (acc.set x.fst x.snd, count + acc.size))
