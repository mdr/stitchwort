-- expect-error: E-INSTANCE-HEAD
-- An instance of an interface over a type constructor is for a type name
-- with one argument left open (docs/proposals/lawful-monad.md §4.5): the
-- lambda's variable is one argument of the type, and the others are
-- distinct variables. `a => List (List a)` is more specific than that, so
-- it would overlap `Functor List`. The accepted neighbours are in
-- examples/accept/interfaces-type-constructor.sw.

import Std (List)

interface Functor (f: Type → Type) = { map: [a b: Type] → f a → (a → b) → f b }

instance nestedFunctor: Functor (a => List (List a)) := { map = xss g => xss.map (xs => xs.map g) }
