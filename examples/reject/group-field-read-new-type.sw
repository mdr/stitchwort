-- expect-error: E-MUTUAL-CONSTRUCTOR
-- A `new` type of a group has no `.value` to read in the group's fields
-- (SW-7933). Pairs with accept/new-type-in-group.sw.
import Std (List, Nat)

type Wrap =
  | Wrapped (inner: Box) (ok: inner.value = inner.value)
  | Bare

type Box = new (List Wrap)
