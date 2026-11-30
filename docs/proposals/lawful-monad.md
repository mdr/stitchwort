# A lawful `Monad` interface (SW-5309, D3827)

**Status:** proposal, 30 November 2026. Nothing is built. Probes are in
the `lawful-monad/` folder beside this note (a project: `stitchwort.yaml`,
`src/Probe/*.sw`; several fail on purpose, as §1.1 says); each
claim below marked **[measured]** names its probe file. Claims about other
languages are cited in §3, each from a page fetched today.

## In short

A `Monad` whose every instance must prove the three monad laws already
works in Stitchwort today, if it is written as a plain record and the
dictionary is passed by hand: `Option`, `Result` and `List` instances with
their law proofs, a generic `traverse`, and a lemma proved once for every
monad and reused at `Option` and `List` all check, in about 80 lines, with
no axioms. What doesn't work is everything that would make it an
*interface*: the `interface` keyword refuses a parameter that is a type
constructor, `Monad Option` can't be written (only `Monad (a => Option a)`),
and the compiler can't work out which container a generic call is about.
The recommendation is to lift those three limits, keep the laws inside the
interface as `Ord` and `Finite` already do, and then let `let x <- e` find
its `flatMap` through the interface, in a way that leaves today's `Option`
and `Result` code with exactly the terms it has now. Function-shaped monads
(state, parsers) are lawful too, but their proofs rest on `Quot.sound`, the
one axiom already accepted.

## Contents

1. What works today, and what doesn't (probes)
2. Extensionality: which instances can be lawful
3. What other languages do
4. Design options
5. Recommended end state
6. Stages
7. What this shows about Stitchwort
8. Questions for Matt
9. Findings to file
10. Sources

---

## 1. What works today, and what doesn't (probes)

Release binary of `main` at `3fb8873e5`. Run from the probes folder:
`stitchwort check Probe.P11`, and so on.

### 1.1 Results

| Probe | What it tries | Result |
|---|---|---|
| `P01`, `P03` | `interface Functor (f: Type → Type) = { … }`, with and without `: Type 1` | **Fails**, `E-INTERFACE-SHAPE`: "an interface has one parameter, a type … interfaces with several parameters, or over type constructors, aren't supported" (D174, by design) |
| `P02` | The same as a record: `type Functor (f: Type → Type): Type 1 = { map: … }` | Checks |
| `P10` | Instances written `Monad Option`, `Monad (Result e)`, `Monad List` | **Fails**, `E-ARITY`: "`Option` needs 1 argument(s)". A type's name can't be used without its arguments |
| `P11` | The same written `Monad (a => Option a)`, `Monad (a => Result a e)`, `Monad (a => List a)`; generic `join` and `map`; tests | Checks; 3 tests pass |
| `Monad` | **The whole thing**: one record with `pure`, `flatMap` and the three laws as proof fields; `Option`, `Result`, `List` instances with proofs; generic `Monad.join`, `Monad.map`; generic lemmas `Monad.mapId`, `Monad.joinPure` proved from the laws; both used at `Option` | Checks; `audit`: 6 theorems pass; `axioms`: none used |
| `P41` | Generic `traverse` over a list in any monad; `traversePure`, proved once by induction from the left identity law; used at `Option` (stated with `Some`) and `List` (stated with `[x]`) | Checks; no axioms |
| `P23` | How goals print | See §1.3 |
| `P30` | State as a function type `s → (a, s)`; reader `r → a` | Checks. State needs `Quot.funext` (`axioms`: `Quot.sound`); reader's laws hold by `byComputing` alone |
| `P40` | A parser as a named record around a function, `{ run: List Char → Option (a, List Char) }` | Checks; `axioms`: `Quot.sound` |
| `P31` | `Functor` record; `Monad` with a `functor: Functor f` field and a law tying the two `map`s; `Functor.fromMonad`, which builds the functor and its laws from `pure`, `flatMap` and the three monad laws | Checks. `fromMonad`'s composition law needs `Quot.funext` (it rewrites under the continuation's lambda) |
| `P20`, `P21` | A generic call that doesn't name `f`: `join (Some (Some 3))` | **Fails**, `E-TYPE-MISMATCH`: "expected `_f (_f _a)`, but this has type `Option (Option _)`", with the note to write `[f := …]` |
| `P42` | `[auto m: Monad f]` on a plain record | A dictionary in scope is found; `[m := optionMonad]` alone also fixes `f`. With nothing in scope: `E-AUTO-NONE`, whose note is about `Decidable` (finding 4) |
| `P22` | `instance optionInst: Monad (a => Option a)` | **Fails**, `E-INSTANCE-HEAD`: "`Monad (a => Option a)` isn't an interface" |
| `P33` | Recursion through `m.flatMap`'s callback; a list of dictionaries | Recursion passes the termination check. `List (Monad …)` is `E-UNIVERSE`: a dictionary is in `Type 1` |
| `P32`, `P32b`, `P43` | A field with an effect row, as `List.flatMap` has | `{e}` unbound in a field is `E-UNKNOWN-NAME` (a `def`'s signature binds it for you; a field doesn't); with `[e: Effects]` it checks, and then `Option.flatMap` doesn't fit (its callback is pure). `List.flatMap` does fit a pure field with no lambda around it |
| `P34` | `let a <- e` on a program's own type | `E-BIND-TYPE`: "`<-` takes the value out of an `Option` or a `Result`, and this is a `Probe.P34.Thunk`" |
| `P35`, `P38` | Running, and the JavaScript | Runs the same on all three routes. JS in §1.4 |
| `P36`, `P37` | What goals show for a real interface's method, and for today's `<-` | §1.3 |
| `P30Fail` | `Quot.funext s _ _ _ (st => match …)` | **Fails** with a confusing message (finding 5) |

Speed: `check --no-cache Probe.Monad` takes 1.6 s, nearly all of it loading
std; with std cached each probe namespace checks in under 0.1 s
**[measured]**. Nothing here is slow.

### 1.2 The record that works

```
type Monad (f: Type → Type): Type 1 = {
  pure: [a: Type] → a → f a,
  flatMap: [a b: Type] → f a → (a → f b) → f b,
  pureFlatMap: ∀ [a b: Type] (x: a) (k: a → f b) => flatMap (pure x) k = k x,
  flatMapPure: ∀ [a: Type] (m: f a) => flatMap m (x => pure x) = m,
  flatMapAssoc: ∀ [a b c: Type] (m: f a) (k: a → f b) (h: b → f c) =>
    flatMap (flatMap m k) h = flatMap m (x => flatMap (k x) h)
}

def optionMonad: Monad (a => Option a) := {
  pure = x => Some x,
  flatMap = Option.flatMap,
  pureFlatMap = x k => byComputing,
  flatMapPure = match | None | Some _ => byComputing,
  flatMapAssoc = m k h => match m with | None | Some _ => byComputing
}
```

`Result` is the same five lines. `List` takes two small inductions (15
lines), one of which reuses std's `List.flatMapAppend`. A generic lemma and
its use:

```
theorem traversePure ∀ [f: Type → Type] [a: Type] (m: Monad f) (xs: List a):
    traverse m (x => m.pure x) xs = m.pure xs := …   -- induction, a three-step calc

theorem traverseSome ∀ (xs: List Nat): traverse optionMonad (x => Some x) xs = Some xs :=
  traversePure optionMonad xs
```

The second statement is written with `Some`, not `optionMonad.pure`; it is
accepted because the two compute to the same thing. A law can also be used
by `rewrite` on a goal written with the library's own function:
`rewrite optionMonad.flatMapPure x then …` rewrites `Option.flatMap x (y =>
Some y)` (`P23`, `useLaw`).

### 1.3 What goals show

**[measured]**, `P23`, `P36`, `P37`:

```
⊢ Monad.flatMap optionMonad (half n) half = None          -- a dictionary named in the source
  computes to (half n).flatMap half = None
⊢ m.flatMap (m.pure 1) (y => m.pure (y + 1)) = m.pure 2   -- generic code
⊢ Ord.compare x y = Less                                   -- a real interface today, at Nat
  computes to x.compare y = Less
⊢ (Some k).flatMap (h => half h) = None                    -- today's `let h <- half n`
```

So a method applied to a known dictionary prints as the method, with the
instance's own function on the "computes to" line; today's arrow prints the
library's `flatMap` directly, because the elaborator wrote it. §4.4 says
how the arrow keeps that through an interface.

### 1.4 What runs

**[measured]**, `P38`, `P38.generated-excerpt.js.txt`:

```
const quarterDirect  = (v0) => Option.flatMap(half(v0), half);
const quarterGeneric = (v1, v2, v3) => Monad.flatMap(v1)(undefined)(undefined)((v2)(v3))(v2);
const optionMonad = { pure: (v0) => (v1) => ({ tag: "Some", value: v1 }),
                      flatMap: (v0) => (v1) => (… curried Option.flatMap …) };
```

The law fields are erased. The type arguments of a field are not: each
`[a: Type]` of `flatMap`'s type is a real parameter of the stored function,
so a call through a dictionary passes `undefined` twice and makes four
curried calls where the direct call makes one (finding 6). Code at a known
type needn't pay any of this (§4.4).

### 1.5 Friction, in one list

1. No interface over a type constructor (`P01`).
2. A type's name isn't a term without its arguments: `Monad Option` must be
   `Monad (a => Option a)` (`P10`). For `Result` the lambda is needed
   anyway: it is `Result a e`, value first, so "`Result e`" isn't a partial
   application of it.
3. `f` is never worked out from a value: `_f (_f _a)` against `Option
   (Option _)` (`P20`). Every generic call names its dictionary or `f`.
4. Implicit type arguments of a law can't be named in the instance's
   lambda without annotating everything: `[a b c: Type] (x: f a) (g: a → b)
   (h: b → c) => …`; left implicit they print as `a✝` (`P31`).
5. `Quot.funext` takes its two functions explicitly, and `_` for them
   doesn't work (`P30Fail`), so each use writes both sides of the equation
   out again.
6. No rewriting by a set of laws. A generic proof names each law at each
   step in a `calc` (`P41`). That reads well at this size; it is the place
   Lean's `simp` does the work (§3).
7. A dictionary is in `Type 1`, with no universe polymorphism: it can't be
   put in a `List` or a `Type 0` record, and a monad can hold only `Type 0`
   values (`P33`). Nothing in this proposal needs more.

---

## 2. Extensionality: which instances can be lawful

**What Stitchwort has.** The kernel has no function extensionality rule.
It has eta for functions and for records declared with braces, and
quotients with one axiom, `Quot.sound` (docs/core.md, "Quotients").
`Std.Quot.funext` is a *theorem* proved from that axiom, as in Lean 4
(§3): `Quot.funext a b f g h: f = g` for `f g: (x: a) → b x` and `h: ∀ x
=> f x = g x`, at `Type 0`; `stitchwort axioms` reports `Quot.sound` for
anything that uses it, and `audit` accepts it. So every law below can be
stated with plain `=`, and none needs a setoid.

| Instance | Laws proved by | Axioms | Probe |
|---|---|---|---|
| `Option`, `Result` | cases, `byComputing` | none | `Monad` **[measured]** |
| `List` | induction, `List.flatMapAppend`, `List.appendNil` | none | `Monad` **[measured]** |
| Reader, `r → a` | `byComputing` (function eta) | none | `P30` **[measured]** |
| State, `s → (a, s)` | `Quot.funext`, then cases on the pair | `Quot.sound` | `P30` **[measured]** |
| A parser, `{ run: List Char → Option (a, List Char) }` | record eta, `Quot.funext`, cases | `Quot.sound` | `P40` **[measured]** |
| `NonEmptyList`, `Array` | as `List` | none **[expected, not probed]** | |
| Generic: functor composition from the monad laws | `flatMapAssoc`, then `Quot.funext` to rewrite inside the continuation | `Quot.sound` | `P31` **[measured]** |
| Generic: `joinPure`, `mapId`, `traversePure` | the laws directly | none | `Monad`, `P41` **[measured]** |

Three things follow.

- **Data-shaped monads are lawful with no axiom.** These are the ones std
  has.
- **Function-shaped monads are lawful modulo `Quot.sound`**, which is
  already the accepted axiom. A monad whose bind matches on what a function
  returns needs it; one that only passes arguments along (reader) doesn't.
- **Some generic lemmas need it whatever the instance**, because the
  associativity law leaves a law to apply under a lambda. An `Option`
  instance that takes its functor laws from `Functor.fromMonad` would
  report `Quot.sound`; one that proves them by cases doesn't. Std's
  instances should prove theirs directly.

One limit: `Quot.funext` is at `Type 0`. The laws only compare functions
between `Type 0` types, so that is enough; proving two *dictionaries* equal
would compare functions that take a type, and need the `Type 1` copy
(`Quot.funext1`). Nothing proposed needs that.

---

## 3. What other languages do

Each bullet's source is in §10; all were fetched on 30 November 2026.

- **Lean 4.** Operations and laws are separate classes: `class LawfulMonad
  (m) [Monad m] : Prop extends LawfulApplicative m`, and likewise
  `LawfulFunctor`, `LawfulApplicative`, mirroring the hierarchy [L1]. The
  reason given: "not all implementations are required to prove this"; a
  violation "should be considered a bug" [L2]. The laws are stated with
  `=` and registered as rewrite rules (`attribute [simp] pure_bind
  bind_assoc bind_pure_comp`), so `simp` normalises monadic code with them
  [L1]. `LawfulMonad.mk'` takes only `id_map`, `pure_bind` and `bind_assoc`
  and derives the rest [L1]. Function extensionality is a theorem from
  `Quot.sound` [L3], and `StateT` and `ReaderT` are proved lawful with it
  [L4].
- **Haskell.** Laws are in the documentation only: "Instances of `Monad`
  should satisfy the following" [H1]. The known cost: `ListT` shipped in
  transformers for years although "`ListT m` isn't always a monad" [H2].
  Laws are tested with QuickCheck (quickcheck-classes) [H3].
- **Idris.** Idris 1's contrib had `VerifiedFunctor`, `VerifiedApplicative`
  and `VerifiedMonad` as sub-interfaces with proofs, for `Maybe`, `List`,
  `Either a`, `Pair a` and `Vect n` only, and with pointwise hypotheses in
  place of funext. Its own comment: "basically unused and difficult to
  implement" [I1]. Idris 2's libraries have no equivalent [I2], and its
  `FunExt` interface is "not meant to be ever implemented" [I3].
- **Agda's standard library** has `RawMonad` only: "currently the monad
  laws are not included here" [A1]. Funext can only be assumed [A2].
  agda2hs has separate lawful records with funext postulated [A3];
  agda-categories puts the laws in the record, up to a setoid's `≈` [A4].
- **Rocq.** coq-ext-lib has `Monad` and a separate `MonadLaws` with `=`;
  its law proofs for reader, option and identity are commented out [C1,
  C2]. std++ deliberately has no law class ("we do not even define a class
  with the monad laws") and proves lemmas per type (`option_bind_assoc`)
  [C3, C4]. math-classes puts laws in a class over setoid equality, with
  `Proper` side conditions [C5]. Funext is an axiom [C6].
- **F\*.** No monad class in the library. An example carries the laws as a
  record field of the class; the direct version is commented out with
  "Fails... due to unification?" [F1]. The book calls adding laws "a
  useful, if challenging exercise" [F2]. Funext is a restricted axiom [F3].
- **Scala cats.** `Monad` has no laws; a separate module `cats-laws`
  mirrors the hierarchy, and `MonadTests` checks the laws as ScalaCheck
  properties [S1, S2, S3]. Unlawful but useful instances are kept apart in
  alleycats [S4].

**What the survey shows.**

- Every general-purpose library that states the laws keeps them out of the
  operations class. The reasons are that proofs are hard or impossible in
  that system for some instances (Lean's opaque or unsafe monads, Agda's
  and Idris's missing funext, Rocq's axiom), or that it has no proofs at
  all (Haskell, Scala).
- Only Lean proves function-shaped instances with plain `=`, and it can
  because funext is a theorem there. Stitchwort is in the same position
  (§2).
- Where proofs were bolted on without that (Idris 1, ext-lib) they
  withered: few instances, proofs commented out.
- The two things that make Lean's laws pleasant are `simp` and `mk'`.
  Stitchwort can copy `mk'` as a helper function today; it has no `simp`.

---

## 4. Design options

### 4.1 Where the laws go

**(a) One interface with law fields** (recommended).

```
interface Monad (f: Type → Type) = { pure, flatMap, pureFlatMap, flatMapPure, flatMapAssoc, … }
```

- It is what Stitchwort already decided for `Ord`, `Add`, `Mul` and
  `Finite` (D154): an instance always comes with its laws, so no generic
  theorem takes an extra "and it's lawful" argument.
- Lean's reason for separating (§3) doesn't apply. Code that doesn't want
  to prove anything already has a route: call the type's own function
  (`x.flatMap f`), or pass a function. And §2 shows no instance std could
  want is unprovable.
- Cost: a program's own monad must prove three laws before `<-` works on
  it. For a data type that is a few lines; for a function type it is
  `Quot.funext` (§2). This is the point of the exercise.

**(b) A plain `Monad` and a `LawfulMonad` that extends it.**

- `<-` and generic programs need only `Monad`; generic theorems take
  `LawfulMonad`.
- It is two interfaces, two instances per type, and a second kind of
  generic theorem, to allow unlawful monads that nobody has asked for. It
  would also be the only std interface whose laws are optional.
- Worth it only if `<-` should work on a type before its laws are proved.
  If that is wanted, a cheaper way is an open goal: `flatMapAssoc = ?`
  checks with a warning and `audit` reports it.

**(c) A minimal `Bind` for `<-` only, with laws.**

- Without `pure` only associativity can be stated, and no generic function
  that returns a value can be written. It makes the arrow work on more
  types and tests nothing of what Matt asked about. Not recommended.

### 4.2 The hierarchy

| Choice | For | Against |
|---|---|---|
| `Monad` alone, `map` derived as a generic function | Smallest | `Option`'s `map` through the interface would be `flatMap x (y => Some (g y))`, not `Option.map`: goals and hashes differ from hand-written code, and the arrow's `map` case (§4.4) breaks |
| **`Functor`, and `Monad` with a `functor: Functor f` field** (recommended) | `Functor` has instances `Monad` can't (`Map k`, `Vec n`, `Array`, `Stream`); the superclass machinery exists (§5.8 of interfaces.md: filled when the literal is built, checked definitionally) and `Ord`'s `eq: DecEq a` is the only use so far, so this tests it; `P31` shows it written out | Each monad instance also proves `mapId` and `mapMap` (two lines by cases for data types) and the coherence law |
| Functor, Applicative, Monad, as Haskell and Lean | Familiar; a validation type that collects errors is applicative and not a monad | Applicative's four laws are the fiddliest, and nothing in the repo would use `ap`: abilities do the sequencing, and `Option.map2` to `map4` exist per type. Add it when a client appears |

The coherence law is one more field of `Monad`: `mapIsFlatMap: functor.map
m g = flatMap m (x => pure (g x))` (`P31`). With it, anything proved about
the derived map holds of the type's own `map`.

**Default methods.** Still none (D161): a default overridden by an
instance needs a proof that the override agrees, which is exactly
`mapIsFlatMap`. In their place, as `Ord.fromCompare` does for `Ord`, a
helper builds a whole instance from the essentials: `Monad.fromFlatMap pure
flatMap pureFlatMap flatMapPure flatMapAssoc`, which defines `map` from
`flatMap` and proves the functor laws and coherence once (`P31`'s
`Functor.fromMonad` is most of it). It is Lean's `LawfulMonad.mk'`. An
instance built with it depends on `Quot.sound` (§2).

### 4.3 Names

- **`flatMap`**, not `bind`: it is what `Option`, `Result` and `List`
  already call it, so known-instance terms and goals read the same as
  hand-written code. `bind` appears nowhere in std.
- **`pure`**, not `some` or `of`: `Some` is a constructor, and Lean,
  Haskell and cats all say `pure`.
- **`map`** in `Functor`.
- Laws named as std names lemmas, by what they're about: `mapId`,
  `mapMap`, `pureFlatMap` (left identity), `flatMapPure` (right identity),
  `flatMapAssoc`, `mapIsFlatMap`. The doc of each gives the textbook name.

### 4.4 How `<-` finds its `flatMap`, and what goals show

Today (`arrow_bind.rs`, `dot.rs:957-1004`): `let p <- e; rest` is a dot
call `e.%bind (p => rest)`; when `e`'s type is known, its head picks
`Std.Option.flatMap` or `Std.Result.flatMap` by name, and a rest written
`Some r` or `Ok r` picks `map` instead.

Through the interface, the same site would:

1. Take the head `D` of `e`'s type, as now (waiting for it as now).
2. Resolve `Monad` at `D` by the existing algorithm (interfaces.md §5.5):
   a dictionary in scope first, else the global instance for `D`.
3. **Project when the instance is known**, by the rule operators already
   use (`interfaces.rs` `method_call`; interfaces.md, "As built (stage
   5)", item 2): if the dictionary is a global instance whose body is a
   record literal and whose `flatMap` field is a definition, the term is
   that definition applied: `Std.Option.flatMap e (p => rest)`. Otherwise
   (a dictionary in scope) it is `Monad.flatMap [m] e (p => rest)`.

With `Option.instMonad = { flatMap = Option.flatMap, … }` step 3 gives the
term today's arrow gives, so **D3823's promise holds unchanged: goals show
`Option.flatMap`, the lemmas apply, and every hash of existing `<-` code
stays the same** **[expected; the probe for the mechanism is `P43`, which
shows a library function accepted as a field with no lambda; stage 3
verifies it with the hash snapshots]**. In generic code the goal shows
`m.flatMap …` and the laws are `m.flatMapAssoc …` (§1.3). For a program's
own instance whose field is a lambda, the goal shows `Monad.flatMap
[Parser.instMonad] p k` with the body on the "computes to" line; writing
the field as a named function avoids that, and the docs should say so.

The `map` case stays as it is for `Some r` and `Ok r` (the parser spots
them) and becomes `Functor.map` through the superclass by the same
projection. In generic code the last line is `Monad.pure r`, which the
parser can't spot, so the term is `flatMap … (p => pure r)`; `mapIsFlatMap`
relates the two when a proof needs it.

**Lists.** `List` would be a lawful instance, so the arrow could mean a
loop. D3823 said it never does, and pointed lists at comprehensions. That
can stay: the arrow keeps `E-BIND-TYPE` for a receiver that is a `List`
at a known type, while generic code used at `List` works. It is Matt's
call (question 4).

### 4.5 What the elaborator has to learn

1. **Interface header** (`interfaces.rs:190`): allow the parameter `f:
   Type → Type`, the interface then being in `Type 1`. The kernel already
   accepts the record (`P02`); nothing changes in `crates/core`, so
   docs/core.md needs no edit.
2. **Instance heads** (`interfaces.rs:400-480`). Today: a type name applied
   to distinct variables. For a constructor interface: a lambda `a => D v₁
   … a … vₙ` with `a` exactly one argument of `D` and the rest distinct
   variables. The lookup key stays (interface, `D`), so "one instance per
   interface and type name" still holds: `Result` gets one `Monad`, over
   its value. `Monad Option` as a spelling of `Monad (a => Option a)`
   (finding 2) is a convenience on top.
3. **Working out `f`** (`P20`). When a call leaves `?f t` against `D args`
   and an obligation `I ?f` is waiting, look up `I`'s instance for `D` and
   try its lambda for `?f`. With one instance per (interface, name) there
   is one candidate, so no guessing. Lean's rule (take the last argument)
   would pick the error side of `Result a e`. Without an interface
   obligation on `?f`, the error stays as it is.
4. **`<-`** as in §4.4.
5. **Superclass check** over a constructor: `Option.instMonad.functor` is
   `Option.instFunctor`, by the existing definitional check.
6. **Derived instances:** none. A data type's `Monad` isn't mechanical.
   `Functor` could be derived later (map each field of the parameter's
   type), as `DecEq`, `Ord`, `Show` and `Finite` are.

**Cost.** One instance lookup per `<-`, by map, as an operator costs
today; the law fields are checked once per instance. Std's instances load
with the interface's file (`std/Monad/`), not the core, so no native pins
change. A term that uses the arrow on `Option` is unchanged, so no check
cache or hash churn beyond the new declarations.

### 4.6 At run time

- **At a known type: no cost.** Projection gives the direct call.
- **Generic code** takes the dictionary as an argument, and today each
  method call through it passes the field's type arguments as `undefined`
  and curries (§1.4). Erasing the type parameters of a polymorphic field,
  as a definition's are erased, would make it one call on one property
  read. That is finding 6; it matters to any record with a polymorphic
  function field, not only this one.
- **Unboxing (D1065)** matters only for function-shaped instances. An
  instance needs a type name, so a parser is a one-field record around its
  function (`P40`), and each `flatMap` allocates the wrapper. Microtypes
  stage 1 leaves out records with type parameters, so `Parser a` isn't
  unboxed today. It doesn't block anything here.
- **Effects.** The interface's `flatMap` takes a pure function. Since
  SW-5323 `Option`'s and `Result`'s combinators take any row, as
  `List.flatMap` does, and all three fit a pure field at the empty row
  (`P43`); calls of `x.flatMap f` by name keep their row, so `let p <- e`
  works in a block that performs an ability (AoC 2018 day 4's
  `solvePart1: {Fail} Option Nat`, `examples/accept/let-arrow-effectful.sw`).
  A row-polymorphic field is expressible (`P32b`, which now accepts
  `Option.flatMap` too), but the laws would then be about effectful
  callbacks, where "equal" needs a handler to state. Not proposed.

  **What this means for stage 4 [measured, SW-5323 probe]:** a call through
  the field has the field's type, not the library function's. With
  `optionBind: Bind (a => Option a) := { flatMap = Option.flatMap }`,
  `optionBind.flatMap m (n => … Fail.fail "big" …)` in a `{Fail}` function
  is `E-ABILITY`, while `Option.flatMap m (n => …)` checks; the pure call
  through the field checks and equals the call by name `byComputing`. The
  instance's field holds `Option.flatMap` instantiated at the empty row when
  the instance is checked against the pure field, and `method_call`'s
  projection (`interfaces.rs`) puts that value in place, after the arguments
  were checked against the field's type. So step 3 as operators do it today
  would turn every effectful `<-` on `Option` or `Result` into
  `E-ABILITY`. Stage 4 must, when the projected field is a definition,
  elaborate the call as a call of that definition by name (what the arrow
  does today: resolve the instance first, then check `p => rest` against the
  definition's own type, with a fresh row), and fall back to the field's
  type only for a dictionary in scope or a lambda field. Its tests keep
  `let-arrow-effectful.sw` checking.

### 4.7 Which std types would be instances

| Type | `Functor` | `Monad` | Note |
|---|---|---|---|
| `Option` | yes | yes | |
| `Result a e`, over `a` | yes | yes | `mapError` is the other side; no instance |
| `List` | yes | yes | |
| `NonEmptyList` | yes | later | `NonEmptyList.flatMap` returns a `List` today; a monadic one would be new |
| `Array` | yes | possible | a record around `List` |
| `Vec n` | yes | no | head `a => Vec a n`, an indexed family |
| `Map k`, over values | yes, if a head with an `auto` parameter is allowed | no | not probed |
| `Stream` | probably | no | equality of streams wasn't probed |
| `Pair a` | one side would have to be chosen | no (needs a monoid) | leave out |
| `Set` | no | no | `map` needs `Ord` on the result |
| `State`, `Emit`, `Fail`, `Abort`, `IO`, `Each`, `Parse` | no | no | abilities: sequencing them is the language's job |
| A program's own parser, state or reader type | yes | yes | lawful with `Quot.funext` (§2) |

---

## 5. Recommended end state

- `interface Functor (f: Type → Type)` with `map`, `mapId`, `mapMap`.
- `interface Monad (f: Type → Type)` with `functor: Functor f`, `pure`,
  `flatMap`, the three laws and `mapIsFlatMap`. Laws inside, as every other
  std interface.
- `Monad.fromFlatMap`, the short way to an instance.
- Instances for `Option`, `Result` and `List`, each field the library's
  existing function, each law proved with no axiom.
- A small generic library in `Monad`'s namespace, with lemmas proved once:
  `Monad.join`, `List.traverse` and `List.sequence` in any monad,
  `joinPure`, `traversePure`, `mapId`, `mapMap`, `flatMapMap`.
- `let p <- e` resolved through `Monad`, projected at known instances so
  that existing code keeps its terms; it then works on a program's own
  lawful monad.
- No `Applicative`, no `LawfulMonad`, no default methods, no `do`.

## 6. Stages

Estimates are agent time, guessed from the size of the probes and of the
code each stage touches; past actuals for similar lanes weren't looked up.

| Stage | What | Model | Est. |
|---|---|---|---|
| 0 | **Elaborator: interfaces over a type constructor.** Header rule, instance heads as lambdas (and the bare-name spelling), lookup by head, the superclass check, errors. Tests: `P01`, `P10`, `P22` turned into accept examples, and reject examples for a bad head. Updates docs/syntax.md, the guide's interfaces page, and both formatters if the bare-name spelling adds syntax (it shouldn't: it is a name) | Opus | 60 min |
| 1 | **Std: `Functor`, `Monad`, `Monad.fromFlatMap`, instances for `Option`, `Result`, `List`** with proofs and API docs. Mostly `Monad.sw` and `P31` moved into std | Sonnet | 30 min |
| 2 | **Generic functions and lemmas** (the list in §5), each used once at an instance in a test or `…Example` theorem. Routine proofs; the statements are fixed by this note | Sonnet | 40 min |
| 3 | **Working out `f`** from an instance (§4.5 item 3), so `Monad.join (Some (Some 3))` checks without naming anything. A unifier change | Opus | 60 min |
| 4 | **`<-` through the interface** (§4.4), with projection. Must show: every hash in the `hash_stability` snapshots unchanged; `P34` with an instance accepted; the `List` rule as Matt decides. Guide and syntax docs; a feature-tour page (a program's own parser monad, with its laws, is a good one) | Opus | 60 min |
| 5 | **Later, each on its own merit:** erase type arguments of polymorphic fields (finding 6); `Functor` for `Map k`, `Vec n`, `Array`; derived `Functor`; `Applicative` if a validation type arrives | Sonnet / Opus | |

Stages 1 and 2 don't have to wait for stage 0 to be *written*: the probes
are that code already, as records. They wait for it to become instances.
Stage 4 is the only one that changes what existing programs elaborate to,
and it changes nothing if projection works as expected.

## 7. What this shows about Stitchwort

**Strengths.**

- The laws, three instances and a generic lemma by induction were written
  and checked in one sitting, with no axiom and no elaborator change. In
  Idris 1 the same thing was "difficult to implement"; in ext-lib the
  proofs are commented out (§3).
- Reuse at an instance is by computation: a theorem about `m.pure` proves a
  statement written with `Some`. No transport lemma, no setoid.
- Function-shaped monads are lawful with plain `=`, which among the
  systems surveyed only Lean also manages, for the same reason: funext
  from quotients.
- `axioms` says exactly which instances and lemmas rest on `Quot.sound`,
  and `audit` holds each instance to its laws.
- The arrow can go through the interface and still show the library's own
  function in goals, because projection at a known instance already exists
  for operators.

**Where it strains.**

- Type constructors are second-class: no interface over one, no name for
  one without its arguments, no inference of one (§1.5, items 1 to 3).
  This is the bulk of the work.
- No universe polymorphism: the interface is in `Type 1`, its containers
  hold `Type 0` values, and `Quot.funext` would need a copy to go higher.
- No rewriting by a set of rules. Generic monadic proofs longer than
  `traversePure` will be long `calc`s where Lean writes `simp`. This is
  the weakness most likely to matter in stage 2 and after.
- Dictionary calls at run time are slower than they need be (§1.4).
- Effects and monads don't meet: the interface is for pure callbacks, so a
  step that needs `IO` beside an `Option` still moves to `Abort`
  (direct-style-option.md's "strongest case against").

## 8. Questions for Matt

In the order a first lane needs them; the orchestrator numbers them.

1. **Lift D174 for this: allow an interface over a type constructor (`f:
   Type → Type`), and build `Functor` and `Monad` in std?** [rec: yes] It
   reverses "`Functor`/`Monad` not now" (D168). The reason then was that
   abilities do the sequencing; the reason now is the test you asked for,
   and the probes say the proving side passes it.
2. **Laws inside `Monad`, as `Ord` and `Finite` have them, so there is no
   unlawful instance?** [rec: yes; (a) in §4.1] The alternative is Lean's
   split (b), which every other library surveyed also uses, for reasons
   that don't hold here.
3. **`Functor` and `Monad`, no `Applicative`?** [rec: yes]
4. **Should `<-` go through `Monad`, so it works on a program's own lawful
   type; and on a `List`, stay an error that points at comprehensions?**
   [rec: yes to both] Needed only before stage 4.
5. **Names: `flatMap`, `pure`, `map`; laws `pureFlatMap`, `flatMapPure`,
   `flatMapAssoc`.** [rec: yes] Small enough to be the orchestrator's call
   if you'd rather not.

Calls made here, reversible: `Monad Option` accepted as a spelling of
`Monad (a => Option a)`; `Result`'s one instance is over its value; no
default methods, `Monad.fromFlatMap` instead; std's instances prove their
functor laws directly so they use no axiom; the interface's `flatMap` takes
a pure function.

## 9. Findings to file

1. **`f` isn't inferred from a value** (`P20`, `P21`): `_f (_f _a)`
   against `Option (Option _)`. Stage 3 if this goes ahead; otherwise a
   gap for any code generic over a container.
2. **A type's name can't be passed without its arguments** (`P10`,
   `E-ARITY`), so `Monad Option` must be `Monad (a => Option a)`. The
   message could at least suggest the lambda.
3. **`{e}` isn't bound for you in a record field** (`P32`,
   `E-UNKNOWN-NAME` for `e`), though it is in a `def`'s signature; a field
   needs `[e: Effects]` and an import (`P32b`).
4. **`E-AUTO-NONE` on a record that isn't `Decidable`** says "no way to
   decide `Monad (a => Option a)` … write a decision procedure: an
   `instance` returning `Decidable …`" (`P42`). For an `auto` parameter of
   another type the note is wrong.
5. **`Quot.funext` is awkward to call** (`P30Fail`). With `_` for the two
   functions it fails with "found: `(x => F x) = (x => F x)`", the two
   sides shown the same, plus `W-MATCH-NOT-FOUND`. A `Function.ext` with
   the types and both functions implicit, taken from the goal, would make
   each use one line; std's `Function` namespace has no such lemma.
6. **Type arguments of a polymorphic record field aren't erased at run
   time** (`P38`, `P38.generated-excerpt.js.txt`): `Monad.flatMap(v1)
   (undefined)(undefined)(x)(k)`, curried, against `Option.flatMap(x, k)`.
7. **Implicit arguments of a proof field can't be named without
   annotating the whole lambda** (`P31`); otherwise they are `a✝` in the
   goal.
8. **`NonEmptyList.flatMap` returns a `List`**; there is no version that
   stays a `NonEmptyList`, which a `Monad` instance (and users) would want.
9. **No rule-set rewriting** (§7). Not a ticket by itself; evidence for
   whichever proof-automation work comes next.
10. Already filed from SW-5285, confirmed here (`P32b`): `Option.flatMap`
    and `Result.flatMap` take only a pure function.

## 10. Sources

Fetched 30 November 2026.

- [L1] Lean 4, `Init/Control/Lawful/Basic.lean`: https://github.com/leanprover/lean4/blob/master/src/Init/Control/Lawful/Basic.lean
- [L2] Lean reference, "Laws": https://lean-lang.org/doc/reference/latest/Functors___-Monads-and--do--Notation/Laws/
- [L3] Lean 4, `Init/Prelude.lean` (funext from quotients): https://github.com/leanprover/lean4/blob/master/src/Init/Prelude.lean
- [L4] Lean 4, `Init/Control/Lawful/Instances.lean`: https://github.com/leanprover/lean4/blob/master/src/Init/Control/Lawful/Instances.lean
- [H1] GHC, `GHC/Internal/Base.hs`: https://github.com/ghc/ghc/blob/master/libraries/ghc-internal/src/GHC/Internal/Base.hs
- [H2] Haskell wiki, "ListT done right": https://wiki.haskell.org/ListT_done_right
- [H3] quickcheck-classes-base, `Test.QuickCheck.Classes.Monad`: https://hackage.haskell.org/package/quickcheck-classes-base-0.6.2.0/docs/src/Test.QuickCheck.Classes.Monad.html
- [I1] Idris 1 contrib, `Interfaces/Verified.idr`: https://github.com/idris-lang/Idris-dev/blob/master/libs/contrib/Interfaces/Verified.idr
- [I2] Idris 2, `Prelude/Interfaces.idr`: https://github.com/idris-lang/Idris2/blob/main/libs/prelude/Prelude/Interfaces.idr
- [I3] Idris 2, `Control/Function/FunExt.idr`: https://github.com/idris-lang/Idris2/blob/main/libs/base/Control/Function/FunExt.idr
- [A1] Agda stdlib, `Effect/Monad.agda`: https://github.com/agda/agda-stdlib/blob/master/src/Effect/Monad.agda
- [A2] Agda stdlib, `Axiom/Extensionality/Propositional.agda`: https://github.com/agda/agda-stdlib/blob/master/src/Axiom/Extensionality/Propositional.agda
- [A3] agda2hs, `Haskell/Law/Monad/Def.agda` and `Haskell/Law/Extensionality.agda`: https://hackage.haskell.org/package/agda2hs-1.4/src/lib/base/Haskell/Law/Monad/Def.agda
- [A4] agda-categories, `Categories/Monad.agda`: https://github.com/agda/agda-categories/blob/master/src/Categories/Monad.agda
- [C1] coq-ext-lib, `Structures/MonadLaws.v`: https://github.com/coq-community/coq-ext-lib/blob/master/theories/Structures/MonadLaws.v
- [C2] coq-ext-lib, `Data/Monads/ReaderMonadLaws.v`: https://github.com/coq-community/coq-ext-lib/blob/master/theories/Data/Monads/ReaderMonadLaws.v
- [C3] std++, `base.v`: https://gitlab.mpi-sws.org/iris/stdpp/-/blob/master/stdpp/base.v
- [C4] std++, `option.v`: https://gitlab.mpi-sws.org/iris/stdpp/-/blob/master/stdpp/option.v
- [C5] math-classes, `interfaces/monads.v`: https://github.com/coq-community/math-classes/blob/master/interfaces/monads.v
- [C6] Rocq stdlib, `Logic/FunctionalExtensionality.v`: https://github.com/rocq-prover/stdlib/blob/master/theories/Logic/FunctionalExtensionality.v
- [F1] F*, `examples/typeclasses/Monad.fst`: https://github.com/FStarLang/FStar/blob/master/examples/typeclasses/Monad.fst
- [F2] F* book, typeclasses chapter: https://github.com/FStarLang/FStar/blob/master/doc/book/PoP-in-FStar/book/part3/part3_typeclasses.rst
- [F3] F*, `FStar.FunctionalExtensionality.fsti`: https://github.com/FStarLang/FStar/blob/master/ulib/FStar.FunctionalExtensionality.fsti
- [S1] cats, `Monad.scala`: https://github.com/typelevel/cats/blob/main/core/src/main/scala/cats/Monad.scala
- [S2] cats, `MonadLaws.scala`: https://github.com/typelevel/cats/blob/main/laws/src/main/scala/cats/laws/MonadLaws.scala
- [S3] cats, `MonadTests.scala` and the law-testing guide: https://github.com/typelevel/cats/blob/main/laws/src/main/scala/cats/laws/discipline/MonadTests.scala
- [S4] cats, alleycats: https://github.com/typelevel/cats/blob/main/docs/alleycats.md

Not verified: user discussion of Lean's split beyond the reference
manual's text; the Agda mailing-list thread on raw structures (the page
refused the fetch); whether F*'s layered effects require law proofs.

In this repo: docs/proposals/interfaces.md (§5.1, §5.8 to §5.10, §5.13,
§5.15, "As built (stage 5)"), docs/proposals/direct-style-option.md,
docs/core.md ("Universes", "Quotients"), `crates/elab/src/std/Quot/Quot.sw`,
`crates/elab/src/interfaces.rs`, `crates/elab/src/arrow_bind.rs`,
`crates/elab/src/dot.rs`.
