namespace Probe.E1

import Std (List, Option, Emit)
import Std.Effect (Effects)

--| An effect-polymorphic functor record: the callback may perform `e`.
type FunctorE (f: Type → Type): Type 1 = {
  map: [a b: Type] → [e: Effects] → f a → (a → {e} b) → {e} f b
}

def listF: FunctorE (a => List a) := { map = List.map }

def optionF: FunctorE (a => Option a) := { map = Option.map }

--| Generic code, effectful callback, through the field.
def shout [f: Type → Type] (d: FunctorE f) (xs: f Nat): {Emit Nat} f Nat := d.map xs (x =>
  Emit.emit x
  x + 1)

--| Generic code, pure callback, through the same field.
def bump [f: Type → Type] (d: FunctorE f) (xs: f Nat): f Nat := d.map xs (x => x + 1)

theorem bumpList: bump listF [1, 2] = [2, 3] := byComputing

theorem shoutList: Emit.toList (() => shout listF [1, 2]) = ([1, 2], [2, 3]) := byComputing

--| A law at the empty row, stated about the polymorphic field, used generically.
theorem pureLawShape ∀ [f: Type → Type]
    (d: FunctorE f) (xs: f Nat)
    (h: ∀ [a: Type] (m: f a) => d.map m (x => x) = m):
    bump d (d.map xs (x => x)) = bump d xs :=
  rewrite h xs

test "effectful callback through a field runs" := Emit.toList (() => shout listF [1, 2]) == ([1, 2], [2, 3])

test "pure callback through the same field runs" := bump optionF (Some 1) == Some 2
