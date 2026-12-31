-- A method on the result of `v.map f`, in a function whose `v` gets its type
-- only from what is around the call: it waits until it is known what the
-- `map` performs, here nothing (SW-9264). Pairs with
-- reject/dot-call-waits-for-row.sw.
import Std (List, Nat, Option, State)

def shifted (n: Nat): {State (List Nat)} Nat :=
  State.modify (v => (v.map (x => x + 1)).reverse)
  n

def shiftedEach (xs: List Nat): {State (List Nat)} List Nat := xs.map (i =>
  State.modify (v => (v.map (x => x + i)).reverse)
  i)

def next (): {State (List Nat)} List Nat := State.gets (v => (v.map (x => x + 1)).reverse)

def size (): {State (List Nat)} Nat := State.gets (v => (v.map (x => x + 1)).length)

def twice (): {State (List Nat)} List Nat := State.gets (v => ((v.map (x => x + 1)).reverse.map (x => x * 2)).reverse)

-- `f` is used only after it is written.
def later (xs: List Nat): {State (List Nat)} Option Nat :=
  let f := v => (v.map (x => x + 1)).length
  Some (f xs)

test "shiftedEach" := State.exec [1, 2, 3] (() => shiftedEach [1, 2]) = [4, 5, 6]
test "next" := State.eval [1, 2] next = [3, 2]
test "size" := State.eval [1, 2] size = 2
test "twice" := State.eval [1, 2] twice = [4, 6]
