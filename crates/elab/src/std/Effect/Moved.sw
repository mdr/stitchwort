--| Loops moved to more abilities. `rows.map view` in a program that performs
--| more than `view` does is a loop of `view`'s abilities, moved to the program's
--| as a whole; `rows.map (row => view row)` is a loop of the program's abilities,
--| each of whose steps is moved. They do the same, which for a list that isn't
--| known takes an induction. Each law here says it of one loop.
--|
--| A law about a loop, such as [`Sql.Steps.map`], is about the second. Where the
--| program has the first, the compiler finds the equation by its mark,
--| `@[loop.moved]`, and moves the goal by it before it tries the law again, so a
--| proof needn't mention any of these. A library file with laws about loops
--| imports them, so that they are loaded with it.
-- (docs/reviews/SW-8873-moved-loops.md)

import Effect (Comp, Effects, bind, translate, SigMap)
import Effect.Comp (Done)

--| Moving a `map` is mapping with the function moved.
@[loop.moved]
theorem Effect.translateMap ∀ [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type] [a b: Type]
    (m: SigMap op1 res1 op2 res2)
    (f: a → Comp op1 res1 b) (xs: List a):
    translate m (List.map [e := Effects.Ops op1 res1] xs f)
      = List.map [e := Effects.Ops op2 res2] xs (x => translate m (f x)) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Eq.trans
        (Effect.translateBind m _ (f x))
        (Effect.bindCong _ _ _ (y =>
          Eq.trans
            (Effect.translateBind m _ (List.map [e := Effects.Ops op1 res1] rest f))
            (Eq.cong (moved => bind moved (ys => Done [y, ..ys])) (Effect.translateMap m f rest))))

--| Moving a `forEach` is moving what it does with each element.
@[loop.moved]
theorem Effect.translateForEach ∀ [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type] [a: Type]
    (m: SigMap op1 res1 op2 res2)
    (f: a → Comp op1 res1 ()) (xs: List a):
    translate m (List.forEach [e := Effects.Ops op1 res1] xs f)
      = List.forEach [e := Effects.Ops op2 res2] xs (x => translate m (f x)) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Eq.trans (Effect.translateBind m _ (f x)) (Effect.bindCong _ _ _ (_ => Effect.translateForEach m f rest))

--| Moving a `filterMap` is filtering and mapping with the function moved.
@[loop.moved]
theorem Effect.translateFilterMap ∀ [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type] [a b: Type]
    (m: SigMap op1 res1 op2 res2)
    (f: a → Comp op1 res1 (Option b)) (xs: List a):
    translate m (List.filterMap [e := Effects.Ops op1 res1] xs f)
      = List.filterMap [e := Effects.Ops op2 res2] xs (x => translate m (f x)) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Eq.trans
        (Effect.translateBind m _ (f x))
        (Effect.bindCong _ _ _ (y =>
          Eq.trans
            (Effect.translateBind m _ (List.filterMap [e := Effects.Ops op1 res1] rest f))
            (Eq.cong (moved => bind moved (ys => Done (List.consSome y ys))) (Effect.translateFilterMap m f rest))))

--| Moving a `flatMap` is mapping with the function moved, and joining the lists.
@[loop.moved]
theorem Effect.translateFlatMap ∀ [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type] [a b: Type]
    (m: SigMap op1 res1 op2 res2)
    (f: a → Comp op1 res1 (List b)) (xs: List a):
    translate m (List.flatMap [e := Effects.Ops op1 res1] xs f)
      = List.flatMap [e := Effects.Ops op2 res2] xs (x => translate m (f x)) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Eq.trans
        (Effect.translateBind m _ (f x))
        (Effect.bindCong _ _ _ (y =>
          Eq.trans
            (Effect.translateBind m _ (List.flatMap [e := Effects.Ops op1 res1] rest f))
            (Eq.cong (moved => bind moved (ys => Done (List.append y ys))) (Effect.translateFlatMap m f rest))))

--| Moving a `foldLeft` is folding with the function moved.
@[loop.moved]
theorem Effect.translateFoldLeft ∀ [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type] [a b: Type]
    (m: SigMap op1 res1 op2 res2)
    (f: b → a → Comp op1 res1 b)
    (xs: List a) (initial: b):
    translate m (List.foldLeft [e := Effects.Ops op1 res1] xs initial f)
      = List.foldLeft [e := Effects.Ops op2 res2] xs initial (y x => translate m (f y x)) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Eq.trans
        (Effect.translateBind m _ (f initial x))
        (Effect.bindCong _ _ _ (y => Effect.translateFoldLeft m f rest y))
