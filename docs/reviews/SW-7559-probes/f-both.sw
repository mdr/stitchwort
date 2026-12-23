-- The Benchmarks Game's fannkuch-redux: for every permutation of 0 .. N-1, in
-- the Game's order, flip the prefix whose length is one more than the first
-- element until that element is 0. Prints the checksum (the flip counts, added
-- and subtracted alternately) and the most flips any permutation took. The
-- argument is N (default 10; `-- 7` for the Game's published 228 and 16).
import Std (Array, Fail, IO, Int, Nat)

def swapAt (perm: Array Nat) (i j: Nat): Array Nat :=
  let x := perm.getOr i 0
  let y := perm.getOr j 0
  (perm.set i y).set j x

--| `perm` with the elements from `low` to `high` reversed.
def reverse (perm: Array Nat) (low high: Nat): Array Nat
    decreasing high - low
:=
  if low < high then reverse (swapAt perm low high) (low + 1) (high - 1) else perm

def copyInto (work order: Array Nat) (i: Nat): Nat → Array Nat
  | Zero => work
  | Succ rest => copyInto (work.set i (order.getOr i 0)) order (i + 1) rest

--| The flips it takes to bring 0 to the front of `perm`.
def countFlips (perm: Array Nat) (flips: Nat): {Partial} (Nat, Array Nat) :=
  let first := perm.getOr 0 0
  if first == 0 then (flips, perm) else countFlips (reverse perm 0 first) (flips + 1)

--| `perm` with the elements from `i + 1` to `last` each moved down one place.
def shiftDown (perm: Array Nat) (i last: Nat): Array Nat
    decreasing last - i
:=
  if i < last then shiftDown (perm.set i (perm.getOr (i + 1) 0)) (i + 1) last else perm

--| `count` with `count[i - 1] = i` for each `i` from `r` down to 2.
def refill (count: Array Nat): Nat → Array Nat
  | Succ (Succ rest) => refill (count.set (Succ rest) (Succ (Succ rest))) (Succ rest)
  | _ => count

--| What the search has found so far.
type Tally = { maxFlips: Nat, checksum: Int }

def Tally.add (tally: Tally) (index flips: Nat): Tally :=
  let signed := if index % 2 == 0 then flips.toInt else -flips.toInt
  { maxFlips = Nat.max tally.maxFlips flips, checksum = tally.checksum + signed }

--| Counts the flips of `order`, permutation number `index`, and goes on to the
--| next. `count` and `r` are the Game's counters for making permutations.
def visit (size: Nat) (work order count: Array Nat) (r index: Nat) (tally: Tally): {Partial} Tally :=
  let count := refill count r
  let (flips, work) := countFlips (copyInto work order 0 size) 0
  nextPermutation size work order count 1 index (tally.add index flips)

--| Rotates the first `r + 1` elements of `order`, and more of them while the
--| counter for `r` is used up, then visits the result.
def nextPermutation (size: Nat) (work order count: Array Nat) (r index: Nat) (tally: Tally): {Partial} Tally :=
  if r == size then tally
  else
    let first := order.getOr 0 0
    let order := (shiftDown order 0 r).set r first
    let remaining := count.getOr r 0 - 1
    let count := count.set r remaining
    if remaining > 0 then visit size work order count r (index + 1) tally
    else nextPermutation size work order count (r + 1) index tally

def main(): {IO, Fail, Partial} () :=
  let size := match IO.args() with
    | [] => 10
    | [text] => Fail.need text.toNat "expected no arguments, or a size"
    | _ => Fail.fail "expected no arguments, or a size"
  let order := Array.tabulate size (i => i)
  let count := Array.replicate size 0
  let tally := visit size (Array.replicate size 0) order count size 0 { maxFlips = 0, checksum = 0 }
  IO.print "${tally.checksum}\nPfannkuchen(${size}) = ${tally.maxFlips}"
