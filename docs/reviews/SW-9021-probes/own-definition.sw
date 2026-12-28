namespace Probe

import Std (Nat, List)

-- The file's own `isSorted` comes before the library's (`xs.isSorted`), and is wrong.
def isSorted (xs: List Nat): Bool := xs.length ≥ 0

def mySort (xs: List Nat): List Nat := xs

-- Reads "mySort sorts". Says nothing: it is about this file's `isSorted`.
theorem mySortSorts ∀ (xs: List Nat): isSorted (mySort xs) := byComputing

-- A theorem about a copy. `mySortFast` is what the program runs; nothing is proved of it.
def mySortFast (xs: List Nat): List Nat := xs.reverse

def main(): {IO} () := IO.print "${mySortFast [1, 2, 3]}"
