-- expect-error: E-AUTO-FALSE
-- The proof waits for the section's record, and is then found false: the
-- field is a field of a field (SW-8061).
namespace AutoWaitsFalse

import Std (FieldOf, Text, auto)

type Weight = { grams: Nat }

type Parcel = { id: Nat, weight: Weight }

type Change (row: Type) = { name: Text, apply: row → row }

def to (field: FieldOf row a) [auto plain: field.steps.length = 1] (x: a): Change row :=
  { name = Text.joinWith (field.steps.map .name) ".", apply = r => field.put r x }

def heavier: Change Parcel := to (.weight.grams) 3
