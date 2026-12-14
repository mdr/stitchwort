-- expect-error: E-RECORD-FIELD
-- Only proof fields are looked for: a data field left out is missing, as
-- is every other field left out beside it, whatever its type.

type Sized (a: Type) = { item: a, size: Nat, positive: size ≠ 0 }

def one: Sized Nat := { size = 1 }
