--| Relations on one type, `r: a → a → Prop`, read as steps: `r x y` says `x`
--| can step to `y`. The reflexive-transitive closure, `Relation.Reaches r x
--| y` (`x` becomes `y` in zero or more steps), with its lemmas and
--| induction principles; the transitive closure,
--| `Relation.ReachesAfterStep`; carrying a closure through a function
--| (`Relation.reachesMap`); normal forms, unique normal forms and
--| confluence (`Relation.confluentOfNormalForm`); and the properties
--| `Reflexive`, `Symmetric` and `Transitive`.

import Relation.ReachesOf (Head, Refl)

-- Properties ----------------------------------------------------------------

--| Every value is related to itself.
def Relation.Reflexive [a: Type] (r: a → a → Prop): Prop := ∀ (x: a) => r x x

--| A relation that holds one way holds the other way too.
def Relation.Symmetric [a: Type] (r: a → a → Prop): Prop := ∀ (x y: a) => r x y → r y x

--| Two related pairs that meet in the middle give a related pair:
--| `r x y` and `r y z` give `r x z`.
def Relation.Transitive [a: Type] (r: a → a → Prop): Prop := ∀ (x y z: a) => r x y → r y z → r x z

-- The reflexive-transitive closure -------------------------------------------

--| The type underneath `Relation.Reaches`, which names the type `a`
--| explicitly; write `Relation.Reaches r x y` instead.
--|
--| A proof is the steps from the front: `Refl` is no step, and `Head step
--| rest` is one step from `x` and then the rest of the way. A proof by
--| induction matches on it and recurses on `rest`.
type Relation.ReachesOf (a: Type) (r: a → a → Prop): a → a → Prop =
  --| No step: every value reaches itself.
  | Refl [x: a]: Relation.ReachesOf a r x x
  --| A step from `x` to `y`, then the rest of the way from `y` to `z`.
  | Head [x: a] [y: a] [z: a] (step: r x y) (rest: Relation.ReachesOf a r y z): Relation.ReachesOf a r x z

--| `x` becomes `y` by steps of `r`, none at all included: the
--| reflexive-transitive closure of `r` (Lean's `Relation.ReflTransGen`).
--|
--| Build one with `Relation.ReachesOf.Refl` (no step) and
--| `Relation.ReachesOf.Head step rest` (a step, then the rest), or with
--| `reachesSingle`, `reachesTrans` and `reachesTail`. Take one apart by
--| matching on those two constructors and recursing on `rest`, or with
--| `reachesHeadInduction` and `reachesTailInduction`.
def Relation.Reaches [a: Type] (r: a → a → Prop) (x y: a): Prop := Relation.ReachesOf a r x y

--| Every value reaches itself, in no steps.
theorem Relation.reachesRefl ∀ [a: Type] (r: a → a → Prop) (x: a): Relation.Reaches r x x := Refl

--| One step is a way there.
theorem Relation.reachesSingle ∀ [a: Type] (r: a → a → Prop) [x y: a] (step: r x y): Relation.Reaches r x y :=
  Head step Refl

--| A step, then a way on from there, is a way: `Relation.ReachesOf.Head`
--| as a lemma.
theorem Relation.reachesHead ∀ [a: Type] (r: a → a → Prop) [x y z: a] (step: r x y)
    (rest: Relation.Reaches r y z):
    Relation.Reaches r x z :=
  Head step rest

--| Two ways in a row are a way.
theorem Relation.reachesTrans ∀ [a: Type] (r: a → a → Prop) [x y z: a]
    (first: Relation.Reaches r x y)
    (second: Relation.Reaches r y z):
    Relation.Reaches r x z :=
  match first with
    | Refl => second
    | Head step rest => Head step (Relation.reachesTrans r rest second)

--| A way, then one more step, is a way.
theorem Relation.reachesTail ∀ [a: Type] (r: a → a → Prop) [x y z: a]
    (rest: Relation.Reaches r x y) (step: r y z):
    Relation.Reaches r x z :=
  Relation.reachesTrans r rest (Relation.reachesSingle r step)

--| The closure is reflexive.
theorem Relation.reachesReflexive ∀ [a: Type] (r: a → a → Prop): Relation.Reflexive (Relation.Reaches r) := x => Refl

--| The closure is transitive.
theorem Relation.reachesTransitive ∀ [a: Type] (r: a → a → Prop): Relation.Transitive (Relation.Reaches r) :=
  x y z first second => Relation.reachesTrans r first second

--| The closure of a symmetric relation is symmetric: a way back takes the
--| same steps in reverse.
theorem Relation.reachesSymmetric ∀ [a: Type] (r: a → a → Prop)
    (symmetric: Relation.Symmetric r):
    Relation.Symmetric (Relation.Reaches r) :=
  x y path =>
    match path with
      | Refl => Refl
      | Head step rest => Relation.reachesTail r (Relation.reachesSymmetric r symmetric _ _ rest) (symmetric _ _ step)

--| A relation that is already reflexive and transitive holds wherever its
--| closure does.
theorem Relation.reachesOfReflexiveTransitive ∀ [a: Type] (r: a → a → Prop)
    (reflexive: Relation.Reflexive r)
    (transitive: Relation.Transitive r) [x y: a]
    (path: Relation.Reaches r x y):
    r x y :=
  match path with
    | Refl => reflexive x
    | Head step rest => transitive _ _ _ step (Relation.reachesOfReflexiveTransitive r reflexive transitive rest)

--| Induction from the end: a property of `z` that each step back keeps
--| holds of every `x` that reaches `z`. `back` may also use that its
--| `y` reaches `z` (Lean's `Relation.ReflTransGen.head_induction_on`).
theorem Relation.reachesHeadInduction ∀ [a: Type] (r: a → a → Prop) [z: a] (p: a → Prop) (done: p z)
    (back: ∀ (x y: a) => r x y → Relation.Reaches r y z → p y → p x) [x: a]
    (path: Relation.Reaches r x z):
    p x :=
  match path with
    | Refl => done
    | Head step rest => back _ _ step rest (Relation.reachesHeadInduction r p done back rest)

--| `reachesTailInduction` for a way that starts with `before`: the
--| property holds at its start `y`, which `x` reaches.
theorem Relation.reachesTailFrom ∀ [a: Type] (r: a → a → Prop) [x: a] (p: a → Prop)
    (more: ∀ (y z: a) => Relation.Reaches r x y → r y z → p y → p z) [y z: a]
    (before: Relation.Reaches r x y) (holds: p y)
    (path: Relation.Reaches r y z):
    p z :=
  match path with
    | Refl => holds
    | Head step rest =>
      Relation.reachesTailFrom r p more (Relation.reachesTail r before step) (more _ _ before step holds) rest

--| Induction from the start: a property of `x` that each further step
--| keeps holds of every `z` that `x` reaches. `more` may also use that
--| its `y` is reached from `x`.
theorem Relation.reachesTailInduction ∀ [a: Type] (r: a → a → Prop) [x: a] (p: a → Prop) (start: p x)
    (more: ∀ (y z: a) => Relation.Reaches r x y → r y z → p y → p z) [z: a]
    (path: Relation.Reaches r x z):
    p z :=
  Relation.reachesTailFrom r p more Refl start path

--| A property that every step keeps is kept along the closure.
theorem Relation.reachesKeeps ∀ [a: Type] (r: a → a → Prop) (p: a → Prop)
    (keeps: ∀ (x y: a) => r x y → p x → p y) [x y: a]
    (path: Relation.Reaches r x y) (holds: p x):
    p y :=
  match path with
    | Refl => holds
    | Head step rest => Relation.reachesKeeps r p keeps rest (keeps _ _ step holds)

--| A function that no step changes is the same at both ends of the
--| closure.
theorem Relation.reachesSameImage ∀ [a b: Type] (r: a → a → Prop) (f: a → b)
    (same: ∀ (x y: a) => r x y → f x = f y) [x y: a]
    (path: Relation.Reaches r x y):
    f x = f y :=
  match path with
    | Refl => byComputing
    | Head step rest => (same _ _ step).trans (Relation.reachesSameImage r f same rest)

-- Through a function -----------------------------------------------------------

--| Steps of `r` that `f` turns into steps of `s`, or into nothing at all,
--| make ways of `r` into ways of `s`. A step whose two ends `f` makes the
--| same drops out.
theorem Relation.reachesMapOrSame ∀ [a b: Type] (r: a → a → Prop) (s: b → b → Prop) (f: a → b)
    (lift: ∀ (x y: a) => r x y → s (f x) (f y) ∨ f x = f y) [x y: a]
    (path: Relation.Reaches r x y):
    Relation.Reaches s (f x) (f y) :=
  match path with
    | Refl => Refl
    | Head step rest =>
      let later := Relation.reachesMapOrSame r s f lift rest
      match lift _ _ step with
        | Inl moved => Head moved later
        | Inr same => rewrite same then later

--| Steps of `r` that `f` turns into steps of `s` make ways of `r` into ways
--| of `s`. With `s` = `r`, this carries a way into a context: a step inside
--| a list is still one with an item in front (`f` = `xs => [item, ..xs]`).
theorem Relation.reachesMap ∀ [a b: Type] (r: a → a → Prop) (s: b → b → Prop) (f: a → b)
    (lift: ∀ (x y: a) => r x y → s (f x) (f y)) [x y: a]
    (path: Relation.Reaches r x y):
    Relation.Reaches s (f x) (f y) :=
  Relation.reachesMapOrSame r s f (x y step => Inl (lift x y step)) path

-- The transitive closure ------------------------------------------------------

--| `x` becomes `z` by at least one step of `r`: the transitive closure of
--| `r` (Lean's `Relation.TransGen`), stated as a first step and then a way
--| on.
def Relation.ReachesAfterStep [a: Type] (r: a → a → Prop) (x z: a): Prop := ∃ (y: a) => r x y ∧ Relation.Reaches r y z

--| One step is a way there in at least one step.
theorem Relation.reachesAfterStepSingle ∀ [a: Type] (r: a → a → Prop) [x y: a] (step: r x y):
    Relation.ReachesAfterStep r x y :=
  (y, step, Refl)

--| A way of at least one step is a way.
theorem Relation.reachesOfAfterStep ∀ [a: Type] (r: a → a → Prop) [x z: a]
    (path: Relation.ReachesAfterStep r x z):
    Relation.Reaches r x z :=
  let (y, step, rest) := path
  Head step rest

--| Two ways of at least one step in a row are one.
theorem Relation.reachesAfterStepTrans ∀ [a: Type] (r: a → a → Prop) [x y z: a]
    (first: Relation.ReachesAfterStep r x y)
    (second: Relation.ReachesAfterStep r y z):
    Relation.ReachesAfterStep r x z :=
  let (middle, step, rest) := first
  (middle, step, Relation.reachesTrans r rest (Relation.reachesOfAfterStep r second))

--| The transitive closure is transitive.
theorem Relation.reachesAfterStepTransitive ∀ [a: Type] (r: a → a → Prop):
    Relation.Transitive (Relation.ReachesAfterStep r) :=
  x y z first second => Relation.reachesAfterStepTrans r first second

-- Normal forms and confluence ---------------------------------------------------

--| `x` can't step anywhere: no `y` has `r x y`.
def Relation.Normal [a: Type] (r: a → a → Prop) (x: a): Prop := ∀ (y: a) => ¬r x y

--| Ways that set out from the same value can always be carried on until
--| they meet (the Church-Rosser property, on the closure): if `x` reaches
--| `y` and `z`, some `w` is reached from both.
def Relation.Confluent [a: Type] (r: a → a → Prop): Prop :=
  ∀ (x y z: a) => Relation.Reaches r x y
    → Relation.Reaches r x z
    → ∃ (w: a) => Relation.Reaches r y w ∧ Relation.Reaches r z w

--| A value in normal form reaches only itself.
theorem Relation.reachesFromNormal ∀ [a: Type] (r: a → a → Prop) [x y: a]
    (normal: Relation.Normal r x)
    (path: Relation.Reaches r x y):
    x = y :=
  match path with
    | Refl => byComputing
    | Head step rest => (normal _ step).impossible

--| With a normal-form function `nf` that no step changes and that leaves a
--| normal form as it is, every normal form `x` reaches is `nf x`.
theorem Relation.reachesNormalIsNf ∀ [a: Type] (r: a → a → Prop) (nf: a → a)
    (same: ∀ (x y: a) => r x y → nf x = nf y)
    (fixes: ∀ (x: a) => Relation.Normal r x → nf x = x) [x y: a]
    (path: Relation.Reaches r x y)
    (normal: Relation.Normal r y):
    y = nf x :=
  (fixes y normal).flipped.trans (Relation.reachesSameImage r nf same path).flipped

--| With a normal-form function `nf` that no step changes and that leaves a
--| normal form as it is, a value reaches at most one normal form.
theorem Relation.normalFormUnique ∀ [a: Type] (r: a → a → Prop) (nf: a → a)
    (same: ∀ (x y: a) => r x y → nf x = nf y)
    (fixes: ∀ (x: a) => Relation.Normal r x → nf x = x) [x y z: a]
    (toFirst: Relation.Reaches r x y)
    (firstNormal: Relation.Normal r y)
    (toSecond: Relation.Reaches r x z)
    (secondNormal: Relation.Normal r z):
    y = z :=
  (Relation.reachesNormalIsNf r nf same fixes toFirst firstNormal).trans
    (Relation.reachesNormalIsNf r nf same fixes toSecond secondNormal).flipped

--| A function `nf` that no step changes, where every value reaches its
--| `nf`, makes the relation confluent: two ways from `x` both carry on to
--| `nf x`.
--|
--| `same` alone isn't enough: with steps `0 → 1`, `0 → 2`, `1 → 1` and
--| `2 → 2`, the constant `nf` changes under no step, but `1` and `2` never
--| meet.
theorem Relation.confluentOfNormalForm ∀ [a: Type] (r: a → a → Prop) (nf: a → a)
    (same: ∀ (x y: a) => r x y → nf x = nf y)
    (reaches: ∀ (x: a) => Relation.Reaches r x (nf x)):
    Relation.Confluent r :=
  x y z toFirst toSecond =>
    let firstMeets := rewrite Eq.flipped (Relation.reachesSameImage r nf same toFirst) at reaches y
    let secondMeets := rewrite Eq.flipped (Relation.reachesSameImage r nf same toSecond) at reaches z
    (nf x, firstMeets, secondMeets)

--| In a confluent relation a value reaches at most one normal form: the
--| two carry on to a meeting point, and neither can step.
theorem Relation.normalUniqueOfConfluent ∀ [a: Type] (r: a → a → Prop)
    (confluent: Relation.Confluent r) [x y z: a]
    (toFirst: Relation.Reaches r x y)
    (firstNormal: Relation.Normal r y)
    (toSecond: Relation.Reaches r x z)
    (secondNormal: Relation.Normal r z):
    y = z :=
  let (w, firstOn, secondOn) := confluent x y z toFirst toSecond
  (Relation.reachesFromNormal r firstNormal firstOn).trans (Relation.reachesFromNormal r secondNormal secondOn).flipped

-- Examples ------------------------------------------------------------------

theorem Relation.reachesExample: Relation.Reaches ((x y: Nat) => x = y + 1) 3 0 :=
  Head
    [y := 2]
    byComputing
    (Head [y := 1] byComputing (Relation.reachesSingle ((x y: Nat) => x = y + 1) [y := 0] byComputing))

theorem Relation.normalExample: Relation.Normal ((x y: Nat) => x = y + 1) 0 := y step => Nat.succNotZero y step.flipped

theorem Relation.countdownExample ∀ (n: Nat): Relation.Reaches ((x y: Nat) => x = y + 1) n 0 := match n with
  | Zero => Refl
  | Succ k => Head [y := k] byComputing (Relation.countdownExample k)

theorem Relation.confluentExample: Relation.Confluent ((x y: Nat) => x = y + 1) :=
  Relation.confluentOfNormalForm ((x y: Nat) => x = y + 1) (n => 0) (x y step => byComputing) Relation.countdownExample
