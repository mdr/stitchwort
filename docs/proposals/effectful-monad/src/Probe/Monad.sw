namespace Probe.Monad

import Std (Eq, List, Option, Result)

--| Design (a): one record with the operations and the three laws as proof
--| fields. Everything here checks today.
type Monad (f: Type → Type): Type 1 = {
  pure: [a: Type] → a → f a,
  flatMap: [a b: Type] → f a → (a → f b) → f b,
  pureFlatMap: ∀ [a b: Type] (x: a) (k: a → f b) => flatMap (pure x) k = k x,
  flatMapPure: ∀ [a: Type] (m: f a) => flatMap m (x => pure x) = m,
  flatMapAssoc: ∀ [a b c: Type] (m: f a) (k: a → f b) (h: b → f c) => flatMap (flatMap m k) h
    = flatMap m (x => flatMap (k x) h)
}

def optionMonad: Monad (a => Option a) := {
  pure = x => Some x,
  flatMap = Option.flatMap,
  pureFlatMap = x k => byComputing,
  flatMapPure = match | None | Some _ => byComputing,
  flatMapAssoc = m k h => match m with | None | Some _ => byComputing
}

def resultMonad [e: Type]: Monad (a => Result a e) := {
  pure = x => Ok x,
  flatMap = Result.flatMap,
  pureFlatMap = x k => byComputing,
  flatMapPure = match | Err _ | Ok _ => byComputing,
  flatMapAssoc = m k h => match m with | Err _ | Ok _ => byComputing
}

theorem listFlatMapPure ∀ (xs: List a): List.flatMap xs (x => [x]) = xs := match xs with
  | [] => byComputing
  | [x, ..rest] => Eq.cong (Cons x) (listFlatMapPure rest)

theorem listFlatMapAssoc ∀ (xs: List a) (k: a → List b) (h: b → List c):
    List.flatMap (List.flatMap xs k) h = List.flatMap xs (x => List.flatMap (k x) h) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      calc List.flatMap (List.flatMap [x, ..rest] k) h
        _ = List.append (List.flatMap (k x) h) (List.flatMap (List.flatMap rest k) h) :=
          List.flatMapAppend h (k x) (List.flatMap rest k)
        _ = List.append (List.flatMap (k x) h) (List.flatMap rest (y => List.flatMap (k y) h)) :=
          Eq.cong (back => List.append (List.flatMap (k x) h) back) (listFlatMapAssoc rest k h)

def listMonad: Monad (a => List a) := {
  pure = x => [x],
  flatMap = xs k => List.flatMap xs k,
  pureFlatMap = x k => List.appendNil (k x),
  flatMapPure = listFlatMapPure,
  flatMapAssoc = listFlatMapAssoc
}

-- Generic functions

def Monad.join [f: Type → Type] [a: Type] (m: Monad f) (x: f (f a)): f a := m.flatMap x (y => y)

def Monad.map [f: Type → Type] [a b: Type] (m: Monad f) (x: f a) (g: a → b): f b := m.flatMap x (y => m.pure (g y))

-- Generic lemmas, proved once from the laws

--| The functor identity law, from the monad's right identity.
theorem Monad.mapId ∀ [f: Type → Type] [a: Type] (m: Monad f) (x: f a): m.map x (y => y) = x := m.flatMapPure x

--| `join` after `pure` gives the value back.
theorem Monad.joinPure ∀ [f: Type → Type] [a: Type] (m: Monad f) (x: f a): m.join (m.pure x) = x :=
  m.pureFlatMap x (y => y)

-- The generic lemma at a specific instance, against the instance's own function

theorem optionJoinSome ∀ (x: Option Nat): optionMonad.join (Some x) = x := Monad.joinPure optionMonad x

theorem optionMapIdStd ∀ (x: Option Nat): Option.flatMap x (y => Some y) = x := Monad.mapId optionMonad x

test "join option" := optionMonad.join (Some (Some 3)) == Some 3
test "join list" := listMonad.join [[1, 2], [3]] == [1, 2, 3]
test "map result" := (resultMonad [e := Text]).map (Ok 2) (n => n + 1) == Ok 3
