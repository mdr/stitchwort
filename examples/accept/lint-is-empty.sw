-- expect-warning: L-IS-EMPTY
-- `xs.length == 0`, on a list, walks the whole list; `xs.isEmpty` looks at
-- its first constructor. The lint `is-empty` says so, and its fix is
-- proved equal by `List.lengthEqZeroIsEmpty`, not by conversion.
import Std (List, Nat, Bool)

def nothing (xs: List Nat): Bool := xs.length == 0

def nothingLeft (xs: List Nat): Bool := 0 == List.length xs

def noPairs (xs: List Nat): Bool := (xs ++ xs).length == 0
