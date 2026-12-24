-- expect-error: E-RECORD-UPDATE
namespace FieldValueDependent

import Std (FieldOf)

type Sized = { size: Nat, small: size < 10 }

def size: FieldOf Sized Nat := .size
