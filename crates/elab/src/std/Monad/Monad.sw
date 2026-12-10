--| `Monad`: containers whose contents can be built from a value (`pure`) and
--| chained (`flatMap`), with the three monad laws. `Option`, `Result` (over
--| its value) and `List` are instances; a program's own parser, state or
--| reader type can be one by proving the same laws.
-- (docs/proposals/lawful-monad.md §4.1-§4.3, §4.7; docs/proposals/effectful-monad.md;
-- SW-6433)

--| A monad: a `Functor` (the field `functor`) that can make a container
--| from one value and continue a container's value with a function that
--| returns another container. The laws are fields, so every instance comes
--| with its proofs:
--|
--| - `pureFlatMap` (left identity): `flatMap (pure x) k = k x`.
--| - `flatMapPure` (right identity): `flatMap m pure = m`.
--| - `flatMapAssoc` (associativity): chaining `k` then `h` is the same
--|   whether grouped around the first step or the second.
--| - `mapIsFlatMap`: the functor's `map` is `flatMap` followed by `pure`, so
--|   what is proved about one holds of the other.
--|
--| An instance's `flatMap` is the type's own function (`Option.flatMap`,
--| `Result.flatMap`, `List.flatMap`), and `functor` is found from the
--| `Functor` instance of the same type.
interface Monad (f: Type → Type) = {
  functor: Functor f,
  pure: [a: Type] → a → f a,
  flatMap: [a b: Type] → f a → (a → f b) → f b,
  pureFlatMap: ∀ [a b: Type] (x: a) (k: a → f b) => flatMap (pure x) k = k x,
  flatMapPure: ∀ [a: Type] (m: f a) => flatMap m (x => pure x) = m,
  flatMapAssoc: ∀ [a b c: Type] (m: f a) (k: a → f b) (h: b → f c) => flatMap (flatMap m k) h
    = flatMap m (x => flatMap (k x) h),
  mapIsFlatMap: ∀ [a b: Type] (m: f a) (g: a → b) => functor.map m g = flatMap m (x => pure (g x))
}

--| `Option`: `pure` is `Some`; `flatMap` is `Option.flatMap`. All laws are
--| by cases on the option.
instance Option.instMonad: Monad Option := {
  pure = x => Some x,
  flatMap = Option.flatMap,
  pureFlatMap = x k => byComputing,
  flatMapPure = match | None | Some _ => byComputing,
  flatMapAssoc = m k h => match m with | None | Some _ => byComputing,
  mapIsFlatMap = m g => match m with | None | Some _ => byComputing
}

--| `Result` over its value: `pure` is `Ok`; the first `Err` stops the chain.
instance Result.instMonad: Monad (a => Result a e) := {
  pure = x => Ok x,
  flatMap = Result.flatMap,
  pureFlatMap = x k => byComputing,
  flatMapPure = match | Err _ | Ok _ => byComputing,
  flatMapAssoc = m k h => match m with | Err _ | Ok _ => byComputing,
  mapIsFlatMap = m g => match m with | Err _ | Ok _ => byComputing
}

--| Right identity for lists: `flatMap` with singletons rebuilds the list.
theorem List.flatMapSingleton ∀ (xs: List a): List.flatMap xs (x => [x]) = xs := match xs with
  | [] => byComputing
  | [x, ..rest] => Eq.cong (Cons x) (List.flatMapSingleton rest)

--| Associativity for lists. Induction on the first list: the cons case
--| distributes `flatMap` over `append` (`List.flatMapAppend`), then the
--| induction hypothesis rewrites the tail.
theorem List.flatMapAssoc ∀ (xs: List a) (k: a → List b) (h: b → List c):
    List.flatMap (List.flatMap xs k) h = List.flatMap xs (x => List.flatMap (k x) h) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      calc List.flatMap (List.flatMap [x, ..rest] k) h
        _ = List.append (List.flatMap (k x) h) (List.flatMap (List.flatMap rest k) h) :=
          List.flatMapAppend h (k x) (List.flatMap rest k)
        _ = List.append (List.flatMap (k x) h) (List.flatMap rest (y => List.flatMap (k y) h)) :=
          Eq.cong (back => List.append (List.flatMap (k x) h) back) (List.flatMapAssoc rest k h)

--| `mapIsFlatMap` for lists: mapping is `flatMap` with singletons.
theorem List.mapIsFlatMap ∀ (xs: List a) (g: a → b): List.map xs g = List.flatMap xs (x => [g x]) := match xs with
  | [] => byComputing
  | [x, ..rest] => Eq.cong (Cons (g x)) (List.mapIsFlatMap rest g)

--| `List`: `pure` is the singleton; `flatMap` is `List.flatMap`.
instance List.instMonad: Monad List := {
  pure = x => [x],
  flatMap = xs k => List.flatMap xs k,
  pureFlatMap = x k => List.appendNil (k x),
  flatMapPure = List.flatMapSingleton,
  flatMapAssoc = List.flatMapAssoc,
  mapIsFlatMap = List.mapIsFlatMap
}

test "Monad.flatMap on an Option" := Monad.flatMap [f := Option] (Some 2) (n => Some (n + 1)) == Some 3
test "Monad.pure on a Result" := Monad.pure [f := a => Result a Text] 4 == Ok 4
test "Monad.flatMap stops at the first Err" :=
  Monad.flatMap [f := a => Result a Text] (Err "no": Result Nat Text) (n => Ok (n + 1)) == Err "no"
test "Monad.flatMap on a List" := Monad.flatMap [f := List] [1, 2] (n => [n, n * 10]) == [1, 10, 2, 20]
test "a monad's functor is its type's Functor" := (Monad.functor [f := Option]).map (Some 1) (n => n + 1) == Some 2
