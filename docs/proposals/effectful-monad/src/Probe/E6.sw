namespace Probe.E6

import Std (List, Option, Emit)
import Std.Effect (Effects)

--| The pure functor of lawful-monad.md §5.
type Functor (f: Type → Type): Type 1 = {
  map: [a b: Type] → f a → (a → b) → f b,
  mapId: ∀ [a: Type] (m: f a) => map m (x => x) = m,
  mapMap: ∀ [a b c: Type] (m: f a) (g: a → b) (h: b → c) => map (map m g) h = map m (x => h (g x))
}

--| A later interface on top of it: the effectful map, tied to the pure one
--| by a coherence law at the empty row, as `mapIsFlatMap` ties `Monad` to
--| `Functor`.
type Traverse (f: Type → Type): Type 1 = {
  functor: Functor f,
  mapIn: [a b: Type] → [e: Effects] → f a → (a → {e} b) → {e} f b,
  mapInPure: ∀ [a b: Type] (m: f a) (g: a → b) => mapIn m g = functor.map m g
}

def optionFunctor: Functor (a => Option a) := {
  map = Option.map,
  mapId = match | None | Some _ => byComputing,
  mapMap = m g h => match m with | None | Some _ => byComputing
}

def optionTraverse: Traverse (a => Option a) :=
  { functor = optionFunctor, mapIn = Option.map, mapInPure = m g => byComputing }

def listFunctor: Functor (a => List a) := { map = List.map, mapId = List.mapId, mapMap = m g h => List.mapMap m h g }

def listTraverse: Traverse (a => List a) := { functor = listFunctor, mapIn = List.map, mapInPure = m g => byComputing }

--| A generic lemma: the effectful map inherits the functor's identity law.
theorem Traverse.mapInId ∀ [f: Type → Type] [a: Type] (t: Traverse f) (m: f a): t.mapIn m (x => x) = m :=
  calc t.mapIn m (x => x)
    _ = t.functor.map m (x => x) := t.mapInPure m (x => x)
    _ = m := t.functor.mapId m
