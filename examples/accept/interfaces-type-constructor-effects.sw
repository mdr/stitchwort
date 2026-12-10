-- An interface over a type constructor whose field is effect-polymorphic
-- (docs/proposals/effectful-monad.md, probe `E1`): the callback may perform
-- the abilities `e`, and so does `map`. The receiver comes first, so std's
-- own `List.map` and `Option.map` are the instances' fields as they are.

import Std (List, Option, Emit)
import Std.Effect (Effects)

interface MapE (f: Type → Type) = {
  map: [a b: Type] → [e: Effects] → f a → (a → {e} b) → {e} f b
}

instance listMapE: MapE List := { map = List.map }

instance optionMapE: MapE (a => Option a) := { map = Option.map }

-- An effectful callback, through the interface.
def shout [f: Type → Type] [auto mapE: MapE f] (xs: f Nat): {Emit Nat} f Nat := MapE.map xs (x =>
  Emit.emit x
  x + 1)

-- A pure callback, through the same field.
def bump [f: Type → Type] [auto mapE: MapE f] (xs: f Nat): f Nat := MapE.map xs (x => x + 1)

theorem shoutList: Emit.toList (() => shout [f := List] [1, 2]) = ([1, 2], [2, 3]) := byComputing

test "an effectful callback runs" := Emit.toList (() => shout [f := List] [1, 2]) == ([1, 2], [2, 3])

test "a pure callback runs" := bump [f := Option] (Some 1) == Some 2
