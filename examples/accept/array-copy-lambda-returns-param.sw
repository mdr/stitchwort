-- expect-warning: W-ARRAY-COPY
-- A lambda returning its own parameter (`x => x`) returns whatever the
-- function calling it handed it: `apply array (x => x)` is `array`, so
-- changing it copies when the caller reads `array` again, and its time
-- charges the copy: the push costs `size + 1`, not 1. A lambda returning
-- a new array returns something fresh, changed in place
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

def hundred: Array Nat := Array.replicate (count := 100) 0

def apply (array: Array Nat) (f: Array Nat → Array Nat): Array Nat := f array

def keepApplied (array: Array Nat): Nat := ((apply array (x => x)).push 1).size + array.size

theorem keepAppliedCopies: keepApplied.time hundred = 106 := byComputing

def appliedFresh (count: Nat): Nat := ((apply (Array.replicate count 0) (x => x)).push 1).size

theorem appliedFreshInPlace ∀ (count: Nat): appliedFresh.time count = count + 5 := byComputing

def keepApplyNew (array: Array Nat): Nat := ((apply array (_ => Array.replicate 3 0)).push 1).size + array.size

theorem keepApplyNewInPlace: keepApplyNew.time hundred = 10 := byComputing
