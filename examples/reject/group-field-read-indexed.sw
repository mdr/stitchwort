-- expect-error: E-MUTUAL-CONSTRUCTOR
-- An indexed type's constructor can't give as its index a field read from a
-- record of its group (SW-7933).
import Std (Nat)

type Counted = { count: Nat, items: Items count }

type Items: Nat -> Type =
  | None: Items 0
  | More (from: Counted): Items from.count
