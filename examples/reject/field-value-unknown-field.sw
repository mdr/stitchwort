-- expect-error: E-CANNOT-INFER
-- Nothing says what the field `total` holds, so nothing says which record
-- `jobs` is a field of (SW-8504).
namespace FieldValueUnknownField

import Std (FieldOf, Nat, Text)

type Group (t: Type) = { key: Nat, total: t }

def nameOf (field: FieldOf (Group t) Nat): Text := "a field"

def name: Text := nameOf .total.jobs
