namespace Probe.E3

import Std (List, Option, Emit, Eq)
import Std.Effect (Effects)
import Probe.Monad (listFlatMapPure, listFlatMapAssoc)

--| An effect-polymorphic `flatMap` with the three laws at the empty row.
type MonadE (f: Type → Type): Type 1 = {
  pure: [a: Type] → a → f a,
  flatMap: [a b: Type] → [e: Effects] → f a → (a → {e} f b) → {e} f b,
  pureFlatMap: ∀ [a b: Type] (x: a) (k: a → f b) => flatMap (pure x) k = k x,
  flatMapPure: ∀ [a: Type] (m: f a) => flatMap m (x => pure x) = m,
  flatMapAssoc: ∀ [a b c: Type] (m: f a) (k: a → f b) (h: b → f c) => flatMap (flatMap m k) h
    = flatMap m (x => flatMap (k x) h)
}

def optionM: MonadE (a => Option a) := {
  pure = x => Some x,
  flatMap = Option.flatMap,
  pureFlatMap = x k => byComputing,
  flatMapPure = match | None | Some _ => byComputing,
  flatMapAssoc = m k h => match m with | None | Some _ => byComputing
}

def listM: MonadE (a => List a) := {
  pure = x => [x],
  flatMap = List.flatMap,
  pureFlatMap = x k => List.appendNil (k x),
  flatMapPure = listFlatMapPure,
  flatMapAssoc = listFlatMapAssoc
}

--| Generic over the container, effectful callback through the field.
def traced [f: Type → Type] (d: MonadE f) (m: f Nat): {Emit Nat} f Nat := d.flatMap m (x =>
  Emit.emit x
  d.pure (x + 1))

theorem tracedOption: Emit.toList (() => traced optionM (Some 4)) = ([4], Some 5) := byComputing

--| Associativity with effectful callbacks fails at `List`: the two sides
--| perform the same emits in different orders.
def k (x: Nat): {Emit Nat} List Nat :=
  Emit.emit x
  [x]

def h (y: Nat): {Emit Nat} List Nat :=
  Emit.emit (y * 10)
  [y]

def leftNested (): {Emit Nat} List Nat := List.flatMap (List.flatMap [1, 2] k) h

def rightNested (): {Emit Nat} List Nat := List.flatMap [1, 2] (x => List.flatMap (k x) h)

theorem leftOrder: Emit.items leftNested = [1, 2, 10, 20] := byComputing

theorem rightOrder: Emit.items rightNested = [1, 10, 2, 20] := byComputing

--| The same two shapes at `Option` agree (one element at most).
def leftOpt (): {Emit Nat} Option Nat :=
  Option.flatMap
    (Option.flatMap (Some 1) (x =>
      Emit.emit x
      Some x))
    (y =>
      Emit.emit (y * 10)
      Some y)

def rightOpt (): {Emit Nat} Option Nat := Option.flatMap (Some 1) (x =>
  Option.flatMap
    (
      Emit.emit x
      Some x)
    (y =>
      Emit.emit (y * 10)
      Some y))

theorem optSame: Emit.items leftOpt = Emit.items rightOpt := byComputing
