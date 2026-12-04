-- An `Array` operation costs what the native that runs it costs, not what
-- its list definition would: `getOr` is one step wherever the index is, and
-- a change (`set`) is charged a copy of the array, `size + 1`, until the time
-- can tell an array nothing else holds from a shared one (D3949). Building an
-- array from a list, or reading its list back, copies the list: its length
-- plus 1 (docs/syntax.md, "Time functions").
import Std (Array, Nat)

def hundred: Array Nat := Array.replicate (count := 100) 0

theorem getOrConstant ∀ (array: Array Nat) (index fallback: Nat): Array.getOr.time array index fallback = 1 :=
  byComputing

theorem getOrMiddle: Array.getOr.time hundred 50 0 = 1 := byComputing

theorem setCopies ∀ (array: Array Nat) (index value: Nat): Array.set.time array index value = array.size + 1 :=
  byComputing

theorem setMiddle: Array.set.time hundred 50 7 = 101 := byComputing

theorem replicateLinear ∀ (count: Nat): Array.replicate.time count 0 = count + 1 := byComputing

-- A caller's derived time adds the natives' times: one call, two reads and
-- one `+`.
def firstTwo (array: Array Nat): Nat := array.getOr 0 0 + array.getOr 1 0

theorem firstTwoConstant ∀ (array: Array Nat): firstTwo.time array = 4 := byComputing

-- Reading the list out of an array copies it.
def elements (array: Array Nat): List Nat := array.toList

theorem elementsLinear: elements.time hundred = 102 := byComputing

-- So does building an array from a list.
def build (xs: List Nat): Array Nat := { toList = xs }

theorem buildLinear: build.time [1, 2, 3] = 5 := byComputing
