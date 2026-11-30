namespace Probe.P31

import Std (Eq, Option, List, Quot)

type Functor (f: Type → Type): Type 1 = {
  map: [a b: Type] → f a → (a → b) → f b,
  mapId: ∀ [a: Type] (x: f a) => map x (y => y) = x,
  mapMap: ∀ [a b c: Type] (x: f a) (g: a → b) (h: b → c) => map (map x g) h = map x (y => h (g y))
}

--| A monad with its functor as a superclass field, and a law tying the two maps together.
type Monad (f: Type → Type): Type 1 = {
  functor: Functor f,
  pure: [a: Type] → a → f a,
  flatMap: [a b: Type] → f a → (a → f b) → f b,
  pureFlatMap: ∀ [a b: Type] (x: a) (k: a → f b) => flatMap (pure x) k = k x,
  flatMapPure: ∀ [a: Type] (m: f a) => flatMap m (x => pure x) = m,
  flatMapAssoc: ∀ [a b c: Type] (m: f a) (k: a → f b) (h: b → f c) => flatMap (flatMap m k) h
    = flatMap m (x => flatMap (k x) h),
  mapIsFlatMap: ∀ [a b: Type] (m: f a) (g: a → b) => functor.map m g = flatMap m (x => pure (g x))
}

def optionFunctor: Functor (a => Option a) := {
  map = Option.map,
  mapId = match | None | Some _ => byComputing,
  mapMap = x g h => match x with | None | Some _ => byComputing
}

def optionMonad: Monad (a => Option a) := {
  functor = optionFunctor,
  pure = x => Some x,
  flatMap = Option.flatMap,
  pureFlatMap = x k => byComputing,
  flatMapPure = match | None | Some _ => byComputing,
  flatMapAssoc = m k h => match m with | None | Some _ => byComputing,
  mapIsFlatMap = m g => match m with | None | Some _ => byComputing
}

--| The "default method" route: a functor built from just `pure`, `flatMap` and
--| the three laws; needs funext for mapMap? (the composition law rewrites under a lambda)
def Functor.fromMonad [f: Type → Type] (pure: [a: Type] → a → f a) (flatMap: [a b: Type] → f a → (a → f b) → f b)
    (pureFlatMap: ∀ [a b: Type] (x: a) (k: a → f b) => flatMap (pure x) k = k x)
    (flatMapPure: ∀ [a: Type] (m: f a) => flatMap m (x => pure x) = m)
    (flatMapAssoc: ∀ [a b c: Type] (m: f a) (k: a → f b) (h: b → f c) => flatMap (flatMap m k) h
      = flatMap m (x => flatMap (k x) h)):
    Functor f :=
  {
    map = m g => flatMap m (x => pure (g x)),
    mapId = m => flatMapPure m,
    mapMap = [a b c: Type] (x: f a) (g: a → b) (h: b → c) =>
      calc flatMap (flatMap x (y => pure (g y))) (z => pure (h z))
        _ = flatMap x (y => flatMap (pure (g y)) (z => pure (h z))) :=
          flatMapAssoc x (y => pure (g y)) (z => pure (h z))
        _ = flatMap x (y => pure (h (g y))) :=
          Eq.cong
            (k => flatMap x k)
            (Quot.funext a (y => f c) (y => flatMap (pure (g y)) (z => pure (h z))) (y => pure (h (g y))) (y =>
              pureFlatMap (g y) (z => pure (h z))))
  }
