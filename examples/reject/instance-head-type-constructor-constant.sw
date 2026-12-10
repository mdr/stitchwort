-- expect-error: E-INSTANCE-HEAD
-- An instance's type constructor must use its argument: `a => List Nat`
-- leaves nothing open, so no type name is left open to find it by
-- (docs/proposals/lawful-monad.md §4.5).

import Std (List)

interface Functor (f: Type → Type) = { map: [a b: Type] → f a → (a → b) → f b }

instance constantFunctor: Functor (a => List Nat) := { map = xs g => xs }
