-- expect-error: E-IMPORT-UNKNOWN
-- A name that an import lists and couldn't bring is the import's error, and
-- not one more at each use, nor for a name in it (SW-9122).
import Absent (gone)
import Std (Nat, Sqll, notThere)

def one: Nat := notThere 1
def two: Nat := notThere 2 + gone 3
def three: Nat := Sqll.table one
def four: Nat := one + two
