-- The Benchmarks Game's fannkuch-redux: for every permutation of 0 .. N-1, in
-- the Game's order, flip the prefix whose length is one more than the first
-- element until that element is 0. Prints the checksum (the flip counts, added
-- and subtracted alternately) and the most flips any permutation took. The
-- argument is N.
--
-- Idioms: recursive functions over arrays, `termination_by` where the measure
-- is plain and `partial def` where it isn't (reference, "Recursive
-- Definitions",
-- lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/);
-- arrays updated in place while there is one reference to them, with
-- `swapIfInBounds`, `set!` and `[i]!` (reference, "Arrays",
-- lean-lang.org/doc/reference/latest/Basic-Types/Arrays/). The copy of `order`
-- to flip is the first swap on it. Written with `while` and several `let mut`
-- in `Id.run do`, the loops took about 2.3 times as many cycles. The rotation
-- returns an `Option` rather than calling `visit` back, since a `mutual` pair
-- of the two grew the stack with every permutation.

def reverse (perm : Array Nat) (low high : Nat) : Array Nat :=
  if low < high then reverse (perm.swapIfInBounds low high) (low + 1) (high - 1) else perm
termination_by high - low

partial def countFlips (perm : Array Nat) (flips : Nat := 0) : Nat :=
  let first := perm[0]!
  if first == 0 then flips else countFlips (reverse perm 0 first) (flips + 1)

structure Tally where
  maxFlips : Nat
  checksum : Int
deriving Inhabited

def Tally.add (tally : Tally) (index flips : Nat) : Tally :=
  let signed : Int := if index % 2 == 0 then flips else -flips
  { maxFlips := max tally.maxFlips flips, checksum := tally.checksum + signed }

def refill (count : Array Nat) : Nat → Array Nat
  | r + 2 => refill (count.set! (r + 1) (r + 2)) (r + 1)
  | _ => count

def shiftDown (perm : Array Nat) (i last : Nat) : Array Nat :=
  if i < last then shiftDown (perm.set! i perm[i + 1]!) (i + 1) last else perm
termination_by last - i

/-- Rotates to the next permutation: `none` when there are no more. -/
partial def nextPermutation (size : Nat) (order count : Array Nat) (r : Nat) :
    Option (Array Nat × Array Nat × Nat) :=
  if r == size then none
  else
    let first := order[0]!
    let order := (shiftDown order 0 r).set! r first
    let remaining := count[r]! - 1
    let count := count.set! r remaining
    if remaining > 0 then some (order, count, r)
    else nextPermutation size order count (r + 1)

partial def visit (size : Nat) (order count : Array Nat) (r index : Nat) (tally : Tally) : Tally :=
  let count := refill count r
  let flips := countFlips order
  let tally := tally.add index flips
  match nextPermutation size order count 1 with
  | none => tally
  | some (order, count, r) => visit size order count r (index + 1) tally

def fannkuch (size : Nat) : Tally :=
  visit size (Array.range size) (Array.replicate size 0) size 0 { maxFlips := 0, checksum := 0 }

def main (args : List String) : IO Unit := do
  let size := match args with
    | [text] => text.toNat!
    | _ => 10
  let tally := fannkuch size
  IO.println s!"{tally.checksum}\nPfannkuchen({size}) = {tally.maxFlips}"
