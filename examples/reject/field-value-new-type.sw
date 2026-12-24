-- expect-error: E-NOT-A-FIELD
-- A `new` type's `.value` is not a record's field.
namespace FieldValueNewType

import Std (FieldOf)

type Id = new Nat

def inside: FieldOf Id Nat := .value
