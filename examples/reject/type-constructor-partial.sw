-- expect-error: E-ARITY
-- A type's name alone is a type constructor (`Functor Option`), but a type
-- given some of its arguments isn't: `Result e` would leave `Result`'s last
-- argument, its error, open, where the value is usually meant. The lambda
-- says which is open: `Functor (a => Result a e)`
-- (docs/proposals/lawful-monad.md §1.5).

import Std (Result)

interface Functor (f: Type → Type) = { map: [a b: Type] → f a → (a → b) → f b }

instance resultFunctor: Functor (Result e) := { map = Result.map }
