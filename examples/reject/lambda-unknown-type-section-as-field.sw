-- expect-error: E-TYPE-MISMATCH
-- A section passed where nothing says yet what is expected is a function
-- (SW-8115), and isn't made a field by what comes after it: the message
-- says to write the field's type with it.

import Std (FieldOf, Nat, Text)

type Item = { label: Text, weight: Nat }

def bothOf (first second: a): a := first

def weight: FieldOf Item Nat := .weight

def count: Nat :=
  let both := bothOf (.weight) weight
  1
