-- expect-error: E-ABILITY
-- A `Monad` instance whose `flatMap` is a lambda has no definition for
-- `<-` to call by name, so the rest of the block is checked against the
-- interface's field, which takes a pure function: performing `Fail` there is
-- refused (SW-6436). Writing the field as a named function whose callback
-- may perform an ability, as `examples/accept/let-arrow-monad.sw` does,
-- allows it.

import Std (Functor, Monad, Fail)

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

def checked (n: Nat): {Fail} Box Nat := if n < 100 then { value = n } else Fail.fail "too big"

def checkedSum (x: Box Nat) (y: Nat): {Fail} Box Nat :=
  let a <- x
  let b <- checked y
  { value = a + b }
