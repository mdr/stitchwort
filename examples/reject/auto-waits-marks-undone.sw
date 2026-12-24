-- expect-error: E-AUTO-FALSE
-- The first proof waits for the section, and its first message showed a
-- term stuck on `hole`'s goal; it is then found, so the declaration isn't
-- waiting for the goal, and its real error is reported (SW-8061).
namespace AutoWaitsMarks

import Std (FieldOf, auto)

type Parcel = { id: Nat, owner: Text }

type Change (row: Type) = { n: Nat }

def hole: Nat := ?

def holed (field: FieldOf row a) [auto plain: field.steps.length + hole = 1 + hole] (x: a): Change row := { n = 1 }

def small (n: Nat) [auto fits: n ≤ 3]: Nat := n

def both: (Change Parcel, Nat) := (holed (.owner) "eve", small 7)
