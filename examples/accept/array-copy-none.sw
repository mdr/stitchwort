-- Changes that are in place get no `W-ARRAY-COPY`: a fresh array, a
-- parameter at its last use, a `foldLeft` accumulator, a record taken apart
-- and rebuilt, an old version named only in a proof, and a copy made on
-- purpose with `Array.copy` (docs/codes/W-ARRAY-COPY.md).
import Std (Array, List, Nat)

def freshSet (count: Nat): Array Nat := (Array.replicate count 0).set 0 1

-- Read first, then change: the read holds nothing afterwards.
def bumpAt (array: Array Nat) (i: Nat): Array Nat := array.set i (array.getOr i 0 + 1)

def tally (counts: Array Nat) (xs: List Nat): Array Nat := xs.foldLeft counts (acc x => acc.set x (acc.getOr x 0 + 1))

type Sized = { cells: Array Nat, length: Nat, sized: cells.size = length }

def Sized.mark (table: Sized) (i: Nat): Sized := match table with
  | { cells, length, sized } => { cells = cells.set i 1, length, sized = rewrite Array.sizeSet cells i 1 then sized }

-- A record passed on at its last use to a function that changes its array
-- field, and the result passed on again: `mark` keeps the record's `length`,
-- so its result is unshared when the record it was given is.
def markTwice (table: Sized) (i: Nat): Sized := (table.mark i).mark (i + 1)

def markAll (table: Sized) (xs: List Nat): Sized := xs.foldLeft table (acc x => acc.mark x)

-- Both versions kept on purpose.
def beforeAndAfter (array: Array Nat) (i: Nat): (Array Nat, Array Nat) := (array, array.copy.set i 1)

-- No arrays at all: nothing to analyse.
def double (n: Nat): Nat := n + n

theorem copySame ∀ (array: Array Nat): array.copy = array := Array.copyEq array

test "a copy leaves the original as it was" := beforeAndAfter [0, 0].toArray 1 == ([0, 0].toArray, [0, 1].toArray)
