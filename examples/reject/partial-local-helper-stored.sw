-- expect-error: E-PARTIAL
-- A local helper that calls a callback in `e` is partial when `e` is, so it
-- can't go where only total code can: here `Job` holds a function in a total
-- row, so `viaHelper` takes only total callbacks (D1215), whether the callback
-- is stored itself or through a helper (SW-7863).
import Std.Effect (Effects)

type Job (e: Effects): Type =
  | MkJob (run: Nat → {e} Nat)

def viaHelper (f: Nat → {e} Nat): {e} Nat :=
  let helper := (n: Nat) =>
    let found := f n
    found + 1
  Job.run (MkJob helper) 3

test "a total callback" := viaHelper (n => n * 2) == 7

def spin (n: Nat): {Partial} Nat := spin (n + 1)

def partialJob(): {Partial} Nat := viaHelper spin
