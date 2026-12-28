-- metrics: retry last_check: rescued
-- A lambda without parameter types, applied where it is written: its
-- parameters' types come from all its arguments, lists and literals too, before
-- `b.length` is looked up. (SW-3901)
import Std (Bool, List, Nat, Text)

def both: Nat := ((a) (b) => a.length + b.length) [1] [True]

def second: Nat := ((a) (b) => a + b.length) 1 "two"

def unused: Nat := ((a) (b) => a.length) [1] [True]

test "each argument gives its parameter's type" := both == 2 ∧ second == 4 ∧ unused == 1
