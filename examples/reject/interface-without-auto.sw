-- expect-error: E-PARSE
-- An interface is asked for with a parameter that has a name and is `auto`: the error shows it, with the types as they were written.
import Std (Bool, DecEq, List, Nat, Ord)

def equal [Eq a] (x y: a): Bool := True

def ordered [Ord a] (x y: a): Bool := True

def orderedLists (xs: List a) [Ord (List a)]: Nat := 1

-- A capital alone is as likely a type parameter.
def alone [A] (x: Nat): Nat := x
