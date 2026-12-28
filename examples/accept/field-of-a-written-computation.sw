-- A value whose type is written as a computation's, `Effect.Comp … Nat`, is run
-- where a field is wanted of it, and the field is looked up on its result. So
-- the library file that declares `Nat.max` is loaded for `count.max 1`, which was
-- an internal error unless something else named that file; and `Shop.total`, which is
-- declared further on, is checked before `early` (SW-8778).
import Std (Effect)

type Shop = { sold: Nat }

def atLeastOne (count: Effect.Comp Effect.NoOp Effect.NoRes Nat): Nat := count.max 1

def early (shop: Effect.Comp Effect.NoOp Effect.NoRes Shop): Nat := shop.total

def Shop.total (shop: Shop): Nat := shop.sold
