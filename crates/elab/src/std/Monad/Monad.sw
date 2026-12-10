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

--| An instance for a program's own type from the essentials: `pure`,
--| `flatMap` and the three monad laws. The functor is `map x g = flatMap x
--| (y => pure (g y))`, its laws and `mapIsFlatMap` proved here once. Use it
--| for your own types; std's `Option`, `Result` and `List` use their own
--| `map` functions as fields instead, so they read as hand-written code.
--| The composition law `mapMap` rewrites under a lambda, so an instance
--| built this way depends on function extensionality (`Quot.funext`).
def Monad.fromFlatMap [f: Type → Type] (pure: [a: Type] → a → f a) (flatMap: [a b: Type] → f a → (a → f b) → f b)
    (pureFlatMap: ∀ [a b: Type] (x: a) (k: a → f b) => flatMap (pure x) k = k x)
    (flatMapPure: ∀ [a: Type] (m: f a) => flatMap m (x => pure x) = m)
    (flatMapAssoc: ∀ [a b c: Type] (m: f a) (k: a → f b) (h: b → f c) => flatMap (flatMap m k) h
      = flatMap m (x => flatMap (k x) h)):
    Monad f :=
  {
    functor = {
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
    },
    pure = pure,
    flatMap = flatMap,
    pureFlatMap = pureFlatMap,
    flatMapPure = flatMapPure,
    flatMapAssoc = flatMapAssoc,
    mapIsFlatMap = m g => byComputing
  }

--| Flattens one level: a container of containers becomes one container.
--| `Monad.join [f := Option] (Some (Some 3))` is `Some 3`; on a list it is
--| concatenation.
def Monad.join [f: Type → Type] [a: Type] [auto monad: Monad f] (x: f (f a)): f a := Monad.flatMap [f := f] x (y => y)

--| Flattening a container made with `pure` gives back what was in it
--| (`join (pure x) = x`): the left identity law at the identity function.
theorem Monad.joinPure ∀ [f: Type → Type] [a: Type]
    [auto monad: Monad f] (x: f a):
    Monad.join [f := f] (Monad.pure [f := f] x) = x :=
  Monad.pureFlatMap [f := f] x (y => y)

--| The functor's `map` obeys the identity law, derived from the monad laws
--| alone: `map` is `flatMap` and `pure` (`mapIsFlatMap`), and `flatMapPure`
--| finishes.
theorem Monad.mapId ∀ [f: Type → Type] [a: Type] [auto monad: Monad f] (x: f a): Functor.map [f := f] x (y => y) = x :=
  Eq.trans (Monad.mapIsFlatMap [f := f] x (y => y)) (Monad.flatMapPure [f := f] x)

--| Mapping `g` then `h` is mapping their composition, derived from the
--| monad laws: both maps are `flatMap`s (`mapIsFlatMap`), associativity
--| merges them, and `pureFlatMap` under the binder (by `Quot.funext`)
--| collapses the inner step.
theorem Monad.mapMap ∀ [f: Type → Type] [a b c: Type]
    [auto monad: Monad f]
    (x: f a) (g: a → b) (h: b → c):
    Functor.map [f := f] (Functor.map [f := f] x g) h = Functor.map [f := f] x (y => h (g y)) :=
  calc Functor.map [f := f] (Functor.map [f := f] x g) h
    _ = Monad.flatMap [f := f] (Functor.map [f := f] x g) (z => Monad.pure [f := f] (h z)) :=
      Monad.mapIsFlatMap [f := f] (Functor.map [f := f] x g) h
    _ = Monad.flatMap [f := f] (Monad.flatMap [f := f] x (y => Monad.pure [f := f] (g y))) (z =>
        Monad.pure [f := f] (h z)) :=
      Eq.cong (r => Monad.flatMap [f := f] r (z => Monad.pure [f := f] (h z))) (Monad.mapIsFlatMap [f := f] x g)
    _ = Monad.flatMap [f := f] x (y =>
        Monad.flatMap [f := f] (Monad.pure [f := f] (g y)) (z => Monad.pure [f := f] (h z))) :=
      Monad.flatMapAssoc [f := f] x (y => Monad.pure [f := f] (g y)) (z => Monad.pure [f := f] (h z))
    _ = Monad.flatMap [f := f] x (y => Monad.pure [f := f] (h (g y))) :=
      Eq.cong
        (k => Monad.flatMap [f := f] x k)
        (Quot.funext a
          (y => f c)
          (y => Monad.flatMap [f := f] (Monad.pure [f := f] (g y)) (z => Monad.pure [f := f] (h z)))
          (y => Monad.pure [f := f] (h (g y)))
          (y => Monad.pureFlatMap [f := f] (g y) (z => Monad.pure [f := f] (h z))))
    _ = Functor.map [f := f] x (y => h (g y)) := (Monad.mapIsFlatMap [f := f] x (y => h (g y))).flipped

--| Chaining after a map is chaining with the composition: `flatMap (map m
--| g) k = flatMap m (x => k (g x))`. By `mapIsFlatMap`, associativity and
--| `pureFlatMap` under the binder.
theorem Monad.flatMapMap ∀ [f: Type → Type] [a b c: Type]
    [auto monad: Monad f]
    (m: f a) (g: a → b) (k: b → f c):
    Monad.flatMap [f := f] (Functor.map [f := f] m g) k = Monad.flatMap [f := f] m (x => k (g x)) :=
  calc Monad.flatMap [f := f] (Functor.map [f := f] m g) k
    _ = Monad.flatMap [f := f] (Monad.flatMap [f := f] m (x => Monad.pure [f := f] (g x))) k :=
      Eq.cong (r => Monad.flatMap [f := f] r k) (Monad.mapIsFlatMap [f := f] m g)
    _ = Monad.flatMap [f := f] m (x => Monad.flatMap [f := f] (Monad.pure [f := f] (g x)) k) :=
      Monad.flatMapAssoc [f := f] m (x => Monad.pure [f := f] (g x)) k
    _ = Monad.flatMap [f := f] m (x => k (g x)) :=
      Eq.cong
        (j => Monad.flatMap [f := f] m j)
        (Quot.funext a (x => f c) (x => Monad.flatMap [f := f] (Monad.pure [f := f] (g x)) k) (x => k (g x)) (x =>
          Monad.pureFlatMap [f := f] (g x) k))

--| `f` of each element in turn, in the monad: the container of all the
--| results, stopping where the monad stops (`None` for `Option`, the first
--| `Err` for `Result`; for `List` every combination). The same shape as
--| [`Result.traverse`], which walks a list inside `Result` only, with a
--| row-polymorphic `f` and a loop; `List.traverse [f := f]` is for any lawful
--| monad, so it is the one to prove things about generically.
def List.traverse [f: Type → Type] [a b: Type] [auto monad: Monad f] (xs: List a) (g: a → f b): f (List b) :=
  match xs with
    | [] => Monad.pure [f := f] []
    | [x, ..rest] => Monad.flatMap [f := f] (g x) (y =>
      Monad.flatMap [f := f] (List.traverse [f := f] rest g) (ys => Monad.pure [f := f] [y, ..ys]))

--| The containers of a list, run in order, as one container of the list:
--| `traverse` with the identity. `List.sequence [Some 1, Some 2]` is `Some
--| [1, 2]` and a `None` anywhere makes it `None`.
def List.sequence [f: Type → Type] [a: Type] [auto monad: Monad f] (xs: List (f a)): f (List a) :=
  List.traverse [f := f] xs (y => y)

--| Traversing with `pure` rebuilds the list inside `pure`. Induction on the
--| list: the cons case is `pureFlatMap` for the head, the induction
--| hypothesis for the tail, then `pureFlatMap` again.
theorem List.traversePure ∀ [f: Type → Type] [a: Type]
    [auto monad: Monad f] (xs: List a):
    List.traverse [f := f] xs (x => Monad.pure [f := f] x) = (Monad.pure [f := f] xs: f (List a)) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      calc List.traverse [f := f] [x, ..rest] (x => Monad.pure [f := f] x)
        _ = Monad.flatMap [f := f] (List.traverse [f := f] rest (x => Monad.pure [f := f] x)) (ys =>
            Monad.pure [f := f] [x, ..ys]) := Monad.pureFlatMap [f := f] x (y =>
          Monad.flatMap [f := f] (List.traverse [f := f] rest (x => Monad.pure [f := f] x)) (ys =>
            Monad.pure [f := f] [y, ..ys]))
        _ = Monad.flatMap [f := f] (Monad.pure [f := f] rest) (ys => Monad.pure [f := f] [x, ..ys]) :=
          Eq.cong (r => Monad.flatMap [f := f] r (ys => Monad.pure [f := f] [x, ..ys])) (List.traversePure rest)
        _ = Monad.pure [f := f] [x, ..rest] := Monad.pureFlatMap [f := f] rest (ys => Monad.pure [f := f] [x, ..ys])

--| `join` at `Option`, against the type's own constructor.
theorem Monad.joinSomeExample ∀ (x: Option Nat): Monad.join [f := Option] (Some x) = x := Monad.joinPure [f := Option] x

--| `mapId` at `Option` is `Option.map`'s own identity law.
theorem Monad.mapIdExample ∀ (x: Option Nat): Option.map x (y => y) = x := Monad.mapId [f := Option] x

--| `mapMap` at `List`.
theorem Monad.mapMapExample ∀ (xs: List Nat) (g h: Nat → Nat):
    List.map (List.map xs g) h = List.map xs (y => h (g y)) :=
  Monad.mapMap [f := List] xs g h

--| `flatMapMap` at `Option`.
theorem Monad.flatMapMapExample ∀ (x: Option Nat) (g: Nat → Nat) (k: Nat → Option Nat):
    Option.flatMap (Option.map x g) k = Option.flatMap x (y => k (g y)) :=
  Monad.flatMapMap [f := Option] x g k

--| `traversePure` at `Option` and at `List`, stated with each type's own `pure`.
theorem List.traverseSomeExample ∀ (xs: List Nat): List.traverse [f := Option] xs (x => Some x) = Some xs :=
  List.traversePure [f := Option] xs

theorem List.traverseSingletonExample ∀ (xs: List Nat): List.traverse [f := List] xs (x => [x]) = [xs] :=
  List.traversePure [f := List] xs

--| A monad of a program's own type from `fromFlatMap`: the identity container.
def Monad.idExample: Monad (a => a) :=
  Monad.fromFlatMap (x => x) (m k => k m) (x k => byComputing) (m => byComputing) (m k h => byComputing)

test "Monad.join on an Option" := Monad.join [f := Option] (Some (Some 3)) == Some 3
test "Monad.join on a List" := Monad.join [f := List] [[1, 2], [3]] == [1, 2, 3]
test "Monad.fromFlatMap's map" := Monad.idExample.functor.map 2 (n => n + 1) == 3
test "List.traverse in Option" := List.traverse [f := Option] [1, 2, 3] (n => Some (n * 2)) == Some [2, 4, 6]
test "List.traverse in Option stops at None" :=
  List.traverse [f := Option] [1, 0, 3] (n => if n > 0 then Some n else None) == None
test "List.traverse in Result keeps the first Err" :=
  List.traverse [f := a => Result a Text] [2, 1, 0] (n => if n > 1 then Ok n else Err (Nat.toText n))
    == (Err "1": Result (List Nat) Text)
test "List.traverse in List is every combination" :=
  List.traverse [f := List] [1, 2] (n => [n, n * 10]) == [[1, 2], [1, 20], [10, 2], [10, 20]]
test "List.sequence in Option" := List.sequence [f := Option] [Some 1, Some 2] == Some [1, 2]
test "List.sequence in Option with a None" := List.sequence [f := Option] [Some 1, None] == None
