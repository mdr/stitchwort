-- expect-error: E-UNSOLVED
-- `rows` is written as a function and the default for `first` needs it too, so
-- the call has a `let` round it. The note still says whose implicit argument
-- it is.
import Std (List, Nat, Text)

type Shop = { rows: List Nat }

def counted (rows: Shop → List Nat) (first: Nat := (rows { rows = [] }).length) [label: Type]: Nat := first

def two: Nat := counted (shop => shop.rows)
