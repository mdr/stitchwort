-- Interfaces over a type constructor (docs/proposals/lawful-monad.md §4.5):
-- the parameter is `f: Type → Type`, and the interface is in `Type 1`.
-- An instance's head is the type constructor, written as the type's name
-- alone (`Functor Option`) or as a lambda that says which argument is left
-- open (`Functor (a => Result a e)`). Either way the instance is found by
-- the type's name, one per interface and name.

import Std (Option, Result, List)

interface Functor (f: Type → Type) = {
  map: [a b: Type] → f a → (a → b) → f b,
  mapId: ∀ [a: Type] (x: f a) => map x (y => y) = x
}

-- A superclass over the same type constructor, checked against the
-- instance found for it.
interface Monad (f: Type → Type): Type 1 = {
  functor: Functor f,
  pure: [a: Type] → a → f a,
  flatMap: [a b: Type] → f a → (a → f b) → f b,
  pureFlatMap: ∀ [a b: Type] (x: a) (k: a → f b) => flatMap (pure x) k = k x
}

instance optionFunctor: Functor Option := { map = Option.map, mapId = match | None | Some _ => byComputing }

instance optionMonad: Monad Option := { pure = x => Some x, flatMap = Option.flatMap, pureFlatMap = x k => byComputing }

-- `Result`'s one instance is over its value, its first argument.
instance resultFunctor: Functor (a => Result a e) := { map = Result.map, mapId = match | Ok _ | Err _ => byComputing }

instance listFunctor: Functor (a => List a) := { map = List.map, mapId = xs => List.mapId xs }

-- Generic code asks for the dictionary as for any interface.
def double [f: Type → Type] [auto functor: Functor f] (x: f Nat): f Nat := Functor.map x (n => 2 * n)

def join [f: Type → Type] [auto monad: Monad f] [a: Type] (x: f (f a)): f a := Monad.flatMap x (y => y)

-- The type constructor is named at the call (working it out from the
-- argument is a later stage); the bare name and the lambda are the same.
test "double an option" := double [f := Option] (Some 4) == Some 8
test "double a list" := double [f := a => List a] [1, 2] == [2, 4]
test "double a result" := double [f := a => Result a Text] (Ok 5) == Ok 10
test "join an option" := join [f := Option] (Some (Some 3)) == Some 3

theorem joinSome: join [f := Option] (Some (Some 3)) = Some 3 := byComputing

-- The superclass of `Monad Option` is `Functor Option`'s instance.
theorem mapThroughMonad ∀ (x: Option Nat): optionMonad.functor.map x (n => n) = x := optionFunctor.mapId x
