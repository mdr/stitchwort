namespace Probe

import Std (Nat, List)

def squares (n: Nat): List Nat := (List.range 0 n).map (k => k * k)

-- A constant is computed once, outside every `.time`.
def table: List Nat := squares 1000

def lookup (i: Nat): Nat := table.getOr i 0

-- The walk along the list is counted (1001 calls); building the thousand squares in `table` is not.
theorem lookupCheap: lookup.time 999 = 1001 := byComputing

def applyAll (f: Nat → Nat) (xs: List Nat): List Nat := xs.map f

-- A time that leaves out what the function passed in costs is refused: `fTime` must be given.
theorem applyAllTime ∀ (xs: List Nat): applyAll.time (k => k + 1) xs ≤ 3 * xs.length + 3 := ?
