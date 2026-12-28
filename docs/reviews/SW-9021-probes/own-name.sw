namespace Probe

import Std (Nat, List)

-- The file's own `length` comes before the library's.
def length (xs: List Nat): Nat := 0

-- Reads as a fact about the length of lists. It is about the `length` above.
theorem lengthAppend ∀ (xs ys: List Nat): length (xs ++ ys) = length xs + length ys := byComputing

-- The dot form still means the library's, so the two spellings now differ.
theorem dotIsLibrary: ([1, 2, 3]: List Nat).length = 3 ∧ length [1, 2, 3] = 0 := Both byComputing byComputing
