-- expect-error: E-NOT-A-FIELD
namespace FieldValueNotARecord

import Std (FieldOf)

def first: FieldOf (List Nat) Nat := .length
