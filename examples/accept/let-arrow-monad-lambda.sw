-- `let p <- e` on a type whose `Monad` instance writes `flatMap` as a
-- lambda (SW-6436): there is no definition to call by name, so the arrow
-- calls the interface's `Monad.flatMap`, and the rest of the block is
-- checked against that field's type, a pure function. A pure block reads as
-- it would for any monad; an effectful one is refused
-- (`examples/reject/let-arrow-monad-lambda-effect.sw`). Writing the field as
-- a named function, as `examples/accept/let-arrow-monad.sw` does, lifts that.

import Std (Functor, Monad)

type Box (a: Type) = { value: a }

instance Box.instFunctor: Functor Box :=
  { map = m g => { value = g m.value }, mapId = x => byComputing, mapMap = x g h => byComputing }

instance Box.instMonad: Monad Box := {
  pure = x => { value = x },
  flatMap = m k => k m.value,
  pureFlatMap = x k => byComputing,
  flatMapPure = m => byComputing,
  flatMapAssoc = m k h => byComputing,
  mapIsFlatMap = m g => byComputing
}

def sum (x y: Box Nat): Box Nat :=
  let a <- x
  let b <- y
  { value = a + b }

test "sum" := (sum { value = 2 } { value = 3 }).value == 5

-- The term is the interface's method, at the instance.
theorem sumIsMethod ∀ (x y: Box Nat):
    sum x y = Monad.flatMap x (a => Monad.flatMap y (b => ({ value = a + b }: Box Nat))) :=
  byComputing
