--| `Functor`: a container whose contents you can change without touching its
--| shape, such as `Option`, `Result` (over its value) and `List`. `Monad`
--| (std/Monad/Monad.sw) has it as its parent.
-- (docs/proposals/lawful-monad.md §4.2, §4.7; docs/proposals/effectful-monad.md;
-- SW-6433)

--| Containers `f` you can map over. `map` changes each value the container
--| holds and keeps its shape (`Option.map`, `Result.map`, `List.map` are
--| the instances' fields as they are, so a use at a known type reads as
--| hand-written code). The laws are the two functor laws: mapping the
--| identity changes nothing (`mapId`), and mapping twice is mapping the
--| composition once (`mapMap`). They are fields, so an instance comes with
--| its proofs.
--|
--| A call works the container out from its argument, by the argument
--| type's instance: `Functor.map (Some 2) g` is over `Option`, and
--| `Functor.map r g` with `r: Result Nat Text` over `a => Result a Text`,
--| the value. Name it, `[f := …]`, where that can't say.
interface Functor (f: Type → Type) = {
  map: [a b: Type] → f a → (a → b) → f b,
  mapId: ∀ [a: Type] (x: f a) => map x (y => y) = x,
  mapMap: ∀ [a b c: Type] (x: f a) (g: a → b) (h: b → c) => map (map x g) h = map x (y => h (g y))
}

--| `Option` maps its value, if it has one.
instance Option.instFunctor: Functor Option := {
  map = Option.map,
  mapId = match | None | Some _ => byComputing,
  mapMap = x g h => match x with | None | Some _ => byComputing
}

--| `Result` is a functor over its value, the first argument; the error is
--| kept as it is.
instance Result.instFunctor: Functor (a => Result a e) := {
  map = Result.map,
  mapId = match | Ok _ | Err _ => byComputing,
  mapMap = x g h => match x with | Ok _ | Err _ => byComputing
}

--| `List` maps every element, in order.
instance List.instFunctor: Functor List :=
  { map = List.map, mapId = xs => List.mapId xs, mapMap = xs g h => List.mapMap xs h g }

test "Functor.map on an Option" := Functor.map [f := Option] (Some 2) (n => n + 1) == Some 3
test "Functor.map on a Result's value" := Functor.map [f := a => Result a Text] (Ok 2) (n => n + 1) == Ok 3
test "Functor.map keeps a Result's error" :=
  Functor.map [f := a => Result a Text] (Err "no": Result Nat Text) (n => n + 1) == Err "no"
test "Functor.map on a List" := Functor.map [f := List] [1, 2, 3] (n => n * 2) == [2, 4, 6]
