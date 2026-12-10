# Effects and the lawful `Functor`/`Monad`: is the door open? (SW-6428)

**Status:** paper, 10 December 2026. Nothing is built and nothing is
proposed for building. It answers Matt's question of 10 Dec: "I'm not
necessarily needing polymorphic monad effectful code anytime soon, but I'm
wondering about leaving the door open."

Background: [lawful-monad.md](lawful-monad.md) (approved, D3961; its
stages 0 to 4 are not built yet: std has no `interface Functor` on `main` at
`428b9b19b`) and [type-former-interfaces.md](type-former-interfaces.md).

How claims are marked:

- **[measured]**: a probe in the `effectful-monad/` folder beside this note
  (a project; `stitchwort check Probe.E1` and so on), run with the main
  checkout's release binary on 10 Dec 2026. `Probe.E5` has three open goals
  on purpose.
- **[read]**: read in the source, cited `file:line`.
- **[inferred]**: my reasoning, not probed.
- Claims about other languages cite a page fetched today (§8); §7 lists
  what I couldn't verify.

## In short

**The door is open, and the approved plan doesn't close it.** Three facts
make that so:

1. An effect-polymorphic field (`map: f a → (a → {e} b) → {e} f b`) already
   checks in a record over a type former, takes std's `List.map` and
   `Option.map` as they are, and runs with pure and effectful callbacks
   **[measured, `E1`]**.
2. The effectful version, if it is ever wanted, is best a **separate
   interface on top of `Functor`**, tied to it by one law ("with a pure
   callback it is the functor's `map`"), exactly as `Monad` is tied to
   `Functor` by `mapIsFlatMap`. That law is `byComputing` for `Option` and
   `List` **[measured, `E6`]**. So nothing in `Functor` or `Monad` has to
   change later, and no row parameter has to be reserved in them now.
3. Putting the row into `Monad`'s own `flatMap` field would be the wrong end
   state anyway: a parser or state monad can't implement it (the callback's
   effects would have to happen when the parser is built, not when it
   runs), and the associativity law is **false** at `List` once callbacks
   perform effects **[measured, `E3`]**. So keeping the approved fields
   pure isn't a compromise to revisit; it is where the effectful design
   would leave them.

Four small things keep the door from closing by accident. All cost nothing
or one test each (§4): fields stay receiver-first and are std's own
row-polymorphic functions; stage 0 accepts a field with a row parameter;
stage 4 calls the instance's definition by name (already required by
lawful-monad.md §4.6); and when type arguments of fields are erased at run
time (its finding 6), row arguments are not.

Two questions for Matt (§6), both "confirm the default".

## Contents

1. What "effect-polymorphic `Functor`/`Monad`" would mean here
2. What the laws would be
3. What other languages do
4. Door-closing analysis
5. Recommendation
6. Questions for Matt
7. What was not verified
8. Sources

---

## 1. What "effect-polymorphic `Functor`/`Monad`" would mean here

### 1.1 How effects are represented

Abilities are data in the core: `a → {E} b` is a function into the tree
type `Effect.Comp` (`Done value | Call o rest`,
`crates/elab/src/std/core/Effect.sw:12-14`), and for a bare row variable
`a → {e} b` is `a → Effect.CompIn e b`, where `CompIn` is defined by cases
on the row: `CompIn Empty b` is `b` itself and `CompIn (Ops op res) b` is
`Comp op res b` (`core/Effect.sw:194`, `:208-210`; docs/core.md,
"Abilities") **[read]**. Sequencing in a row variable is `bindIn`,
likewise by cases (`core/Effect.sw:218-220`). Two consequences used below:

- **A pure use of an effect-polymorphic function is a pure term.**
  `List.map [e := Empty]` has type `List a → (a → b) → List b` by
  computation, not by a coercion. This is why one field can serve both.
- **A fact about "every row" needs a split on the row**, and only std may
  name `Empty`, `Ops`, `CompIn` or `bindIn` (`E-STD-INTERNAL`,
  `crates/elab/src/scope.rs:2885`) **[read]**. A program can pass a row on;
  it can't prove something by cases on one.

Std's own combinators are already row-polymorphic: `List.map`
(`List/Toolkit.sw:31`), `List.flatMap` (`:1156`), `Option.map` and
`Option.flatMap` (`Option/Option.sw:15`, `:9`), `Result.map` and
`Result.flatMap` (`Result/Result.sw:9`, `:19`) **[read]**. So "effectful
`map` on a known type" exists today. The question is only about *generic*
code, which reaches the function through a dictionary.

### 1.2 Three things the phrase could mean

**R1. Row-polymorphic fields.** The interface's callbacks may perform:

```
map:     [a b: Type] → [e: Effects] → f a → (a → {e} b) → {e} f b
flatMap: [a b: Type] → [e: Effects] → f a → (a → {e} f b) → {e} f b
```

What checks today **[measured]**:

| Probe | What | Result |
|---|---|---|
| `E1` | A record `FunctorE` with the `map` field above; `{ map = List.map }` and `{ map = Option.map }`; generic `shout` (callback emits) and `bump` (pure callback) through the field; a theorem by `byComputing` about each; tests | Checks; 2 tests run. The field must be receiver-first: with the callback first, `List.map` doesn't fit (`E-TYPE-MISMATCH`: seen in a first version of `E1`, not kept) and the instance would need a lambda |
| `E2` | The same record with `mapId` and `mapMap` stated about the row-polymorphic field with pure callbacks; `Option` and `List` instances, the `List` one from std's `List.mapId` and `List.mapMap` | Checks. A law written `map m (x => x) = m` settles the field's row to empty with no annotation (an unsolved row unknown is set to the empty row, `crates/elab/src/rows.rs:190-197`) |
| `E3` | `MonadE`: row-polymorphic `flatMap`, pure `pure`, the three monad laws at the empty row; `Option` and `List` instances; generic effectful use | Checks |
| `E3` | Associativity with emitting callbacks at `List` | **The two sides differ**: `[1, 2, 10, 20]` against `[1, 10, 2, 20]`. At `Option` they agree |

As in lawful-monad.md's `P32b`, the field needs `[e: Effects]` written
out: a `def`'s signature binds `{e}` for you
(`crates/elab/src/autobind.rs:541`), a field doesn't (its finding 3).

A limit **[read, not probed]**: a row variable that reaches a field of a
data type stands for total rows only (`crates/elab/src/check.rs:6464-6481`),
so a `Partial` callback probably can't go through such a field, though it
can go to `List.map` by name.

**R2. Code generic over a monad that *is* the effects**, as Haskell's
`Monad m => …` is used. Here the monad would be "computations in row `e`".
`{e} a` alone isn't a type a program can write as a former (`a => {e} a` is
read as a record literal, `E-NOT-A-RECORD`: seen while writing `E5`, not kept in it), but a suspended computation
is: `Monad (a => () → {e} a)`. With that dictionary, lawful-monad.md's
generic `traverse` (its `P41`, unchanged, pure-callback fields) is an
effectful map over a list, and runs in order **[measured, `E5`:
`noisyRuns`, `quiet`]**. Its three laws are left as open goals in `E5`:
none is `byComputing`, because `bindIn e` is stuck on the unknown row, and
a program can't split on the row (§1.1). Std could prove them, the `Ops`
case from `Effect.bindDone` and `Effect.bindAssoc` (`Effect/Laws.sw`, which
use `Quot.sound`) **[inferred]**.

So the approved pure-callback `Monad` already *is* effect-polymorphic in
Haskell's sense, at the cost of thunks at the call site. Nobody should
write code this way in Stitchwort (direct style is the point of abilities),
but it shows the pure interface excludes nothing.

**R3. `<-` with an effectful rest.** `let p <- e` where the lines after it
perform an ability. This works today for `Option` and `Result` because the
arrow calls the library function by name, which keeps its row (SW-5323;
lawful-monad.md §4.6). It is R1 at a known type.

### 1.3 Which containers can have an effectful field at all

An effectful `map` runs the callback once per element, in an order, before
returning the container. That needs the container to hold finitely many
elements that can be listed now:

| Type | Pure `Functor`/`Monad` (approved) | Effectful `map` | Effectful `flatMap` |
|---|---|---|---|
| `Option`, `Result` | both | yes | yes, lawful (one element at most) |
| `List`, `NonEmptyList`, `Array`, `Vec n` | functor; `List` monad | yes | runs, but not associative (`E3`) |
| `Map k` | functor | yes, in key order | no |
| A parser, state or reader (a function inside) | both, with `Quot.funext` | **no**: the callback would run when the value is used, not when `map` returns | **no** |
| `Stream` | functor, probably | no (infinitely many) | no |

**[inferred, the standard result: traversable types are the finitary
containers, [J1]]**. This is the main reason for §5's shape: an interface
whose `map` field is row-polymorphic has strictly fewer instances than
`Functor`, and one whose `flatMap` is has fewer than `Monad`, and the ones
lost are the function-shaped monads lawful-monad.md most wants `<-` to
reach.

An effectful `flatMap` doesn't need its own field: it is the effectful map
followed by the pure `join`. A generic `flatMapIn t j m k := j.join
(t.mapIn m k)` checks, runs, and gives the same emits and result as
`List.flatMap` at `List` **[measured, `E7`]**.

---

## 2. What the laws would be

The callback of an effectful `map` returns a computation, so `map` is what
Haskell calls `traverse`, with "computations in row `e`" as the
applicative. Its laws are therefore the traversal laws, not the functor
laws with a row added.

**The naive laws are false.** Composition, "mapping `g` then `h` is mapping
`h` after `g`", fails for a list as soon as both callbacks perform: the
left side runs every `g` and then every `h`, the right side alternates
them. `E3` shows it for `flatMap` **[measured]**; `map` fails the same way
**[inferred]**. The identity law and the left identity law survive.

| | Laws | Provable today | Cost |
|---|---|---|---|
| **(a)** | **Only at the empty row.** Effectful use is allowed and says nothing | Yes: `E2`, `E3`, with std's existing lemmas and no axiom **[measured]** | None. As a separate interface it is one coherence law, `mapIn m g = functor.map m g` for pure `g`, `byComputing` at `Option` and `List` (`E6`); a generic lemma then moves each functor law across (`E6`, `Traverse.mapInId`) |
| **(b)** | **Relative to a handler**: equal after `Fail.toResult`, `State.run`, `Emit.toList` | Yes, and it is what std does: `Fail.toResultMap` says what `xs.map f` does under `Fail.toResult` (`Fail/Fail.sw:195`), from `Fail.toResultThen` (`:138`) by `match reify`; `State.runThen` (`State/State.sw:123`) **[read]** | One lemma per handler per function. It can't be a field: an interface over `f` can't list the handlers. "Equal under every handler" is no weaker than (c), since rebuilding the tree is a handler **[inferred]** |
| **(c)** | **Equations between computations in the core.** Meaningful here because a computation is a tree: the two sides are equal values of `CompIn e (f b)` | Statable by a program, between thunks (`E5`'s goals). Provable only in std: the proof splits on the row; the `Ops` case rewrites under `Call`'s continuation, so it needs `Quot.funext` as `Effect.bindAssoc` does ([effect-laws-without-quot-sound.md](effect-laws-without-quot-sound.md)) **[read + inferred]** | For std's instances: a proof by cases on the row each, with `Quot.sound`. For a program's own instance: a new way to prove "for every row" without naming `Empty` and `Ops`, which doesn't exist. Not small |
| **(d)** | **The traversal laws** of the literature: identity, naturality (commutes with maps between effects), composition (in the *composed* applicative, which is what repairs the false law above) [H1], [M1] | Identity is (a). Naturality for row embeddings (`Effect.translate`) is statable in std. Composition needs a computation of computations, `{e₁} ({e₂} b)`, and a `Compose` that Stitchwort has no source form for **[inferred]** | Highest. Mathlib does exactly this (`LawfulTraversable`, four laws [M1]); nothing in the repo would use it |
| **(e)** | **One law that pins the behaviour**: the effectful map is `List.map` over the container's elements in order, rebuilt into the same shape. For `List` this is the definition (`List.map [x, ..xs] f` is `f x`, then the rest, then the cons: Lean's `mapM_cons` [L2]) | For `Option`, `Result`, `List`: by computing or one induction **[inferred]** | Needs a `toList` and a rebuild per interface; a design of its own. It is the content of [J1]'s theorem turned into the law |

What the proofs about effectful code in this repo use today is (b), plus
`Effect.Always` (a property of every result): effect-laws-without-quot-sound.md
found the general laws (`Effect.bindDone`, `bindAssoc`) have no users. That
argues for (a) as the interface's law and (b) as lemmas beside it, if this
is ever built: (a) costs nothing and (b) is where the proofs are.

---

## 3. What other languages do

Fetched 10 Dec 2026; sources in §8.

| Language | Effectful `map` | Laws |
|---|---|---|
| **Koka** | One `map`, row-polymorphic: `map(xs : list<a>, f : a -> e b) : e list<b>`; `foreach`, `flatmap`, `filter` the same [K1] | None stated for these in the library source [K1]. Koka has no type-former interface to generalise over |
| **Unison** | One `List.map : (a ->{e} b) -> [a] ->{e} [b]` [U1] | None found; no type classes |
| **Frank** | Effect-polymorphic without writing the variable: "a novel form of effect polymorphism which avoid[s] mentioning effect variables in source code", by "propagating an ambient ability inwards" [F1] | None; a research calculus |
| **Lean 4** | Functions are pure; `Functor.map` takes a pure function. The effectful map is a second function over any monad: `List.mapM [Monad m] (f : α → m β) : m (List β)`, and `mapA` for an applicative [L1] | Separate classes: `LawfulMonad` has instances for `Option`, `Except`, `StateT`, `ReaderT` and the concrete `EStateM ε σ` [L3]. `mapM`'s lemmas (`mapM_pure`, `mapM_map`, `mapM_append`) take `[LawfulMonad m]` [L2]. Mathlib has `LawfulTraversable` with four laws, one of them `traverse_eq_map_id`: with a pure function, `traverse` is `map` [M1] |
| **Haskell** | `Traversable`, a subclass of `Functor`: `traverse` over any `Applicative` | Three laws in the documentation, unchecked: naturality, identity, composition in `Compose` [H1] |
| **Idris 2** | `interface (Functor t, Foldable t) => Traversable t` with `traverse : Applicative f => (a -> f b) -> t a -> f (t b)` [I1] | None in the prelude, as methods or comments [I1] |
| **F\*** | No polymorphism over the effect here: two functions. `FStar.List.map: ('a -> ML 'b) -> list 'a -> ML (list 'b)` "hides `List.Tot.map` which requires, at type-checking time, `f` to be a pure total function" [S1] | Lemmas are about the `Tot` one |
| **Eff** | Not verified (§7) | Handlers as models of an effect's equations is the theory [P1]; the equations are about operations, not about `map` |

Two patterns, and Stitchwort already sits in both:

- Effect-row languages (Koka, Unison, Frank) have one row-polymorphic `map`
  per type and **no interface and no laws**. That is std's `List.map`
  today.
- Languages with lawful interfaces (Lean, Haskell, Idris, Mathlib) keep
  `Functor` pure and put the effectful map in **a separate class above
  it**, whose first law says it agrees with `map` on pure functions. That
  is §5's shape, and `E6`'s `mapInPure` is Mathlib's `traverse_eq_map_id`.

No language found states functor or monad laws directly over effectful
callbacks.

---

## 4. Door-closing analysis

"The effectful version" below means: a later interface (working name
`Traverse`; the name is not proposed) with `functor: Functor f`, a
row-polymorphic `mapIn`, and the coherence law, as in `E6`; a generic
`flatMapIn` from it and `Monad`, as in `E7`; and `<-` accepting an
effectful rest where the type supports it.

### 4.1 The approved design choices

| Choice (lawful-monad.md) | Closes the door? | To keep it open | Cost now |
|---|---|---|---|
| **Fields take pure callbacks** (§8, "calls made here") | No. The effectful version is a new interface above, not a change to these fields (§1.3). Changing them in place later would break every instance whose field is a pure-only function, and exclude parsers and state | Nothing. Don't reserve a row parameter | None |
| **Laws as fields inside `Monad`** (§4.1 (a)) | No. They are statements about pure callbacks and stay true whatever is added above. It would matter only for the in-place design, where each instance would owe effectful laws that `List` can't satisfy (`E3`) | Nothing | None |
| **Hierarchy: `Functor`, then `Monad` with a `functor` field; no `Applicative`** (§4.2) | No, and it helps: the effectful version hangs off `Functor` by the same superclass-and-coherence pattern, so stage 0's superclass check over a type former is the machinery it needs. `Applicative` isn't needed for it: the "applicative" is always the row | Nothing | None |
| **Names `map`, `flatMap`, `pure`** (§4.3) | No. They take the plain names for the pure fields, which is right: the pure ones are the lawful ones. The effectful field needs another name (`mapIn` was std's name for effectful `map` before the two were merged) | Don't use `mapIn`, `flatMapIn` or `Traverse`/`Traversable` for something else in stages 1 and 2. Note that std's "traverse" already means a list walked inside `Option`/`Result` (`Result.traverse`, `Result/Result.sw:35`, itself row-polymorphic), and stage 2's `List.traverse` continues that sense | None (a naming habit) |
| **Field argument order** (receiver first: `map: f a → (a → b) → f b`, as `P31` has it) | It would, if flipped: callback-first fields don't take `List.map` without a lambda (`E1`'s first attempt), and then neither projection (stage 4) nor the coherence law by `byComputing` works | Keep receiver-first, callback last, in stage 1 and in stage 2's generic functions, so an effectful twin has the same shape | None |
| **Instance fields are std's own functions**, not lambdas (§4.4) | No, and it is the thing that keeps the door open: `Option.map` is the pure field at the empty row *and* the effectful field at any row, so coherence is `byComputing` (`E6`) | Stage 1's instances use the row-polymorphic definitions directly (`map = Option.map`); `Monad.fromFlatMap` builds `map` as a lambda, so std's own instances shouldn't be built with it (lawful-monad.md already says they prove their functor laws directly) | None |
| **Instance heads** `a => D v₁ … a … vₙ`, one instance per (interface, `D`) (§4.5 item 2) | No. The effectful version's instances are over the same data types. The rule also happens to admit `a => Effect.Comp op res a`, the Haskell-style instance for computations, should anyone want R2; `a => () → {e} a` it doesn't, and that is fine as a plain dictionary (`E5`) | Nothing | None |
| **D174 lifted for one parameter `f: Type → Type` only** | No. The effectful version doesn't need a second parameter: the row is bound per field (`[e: Effects]`), not per interface | Nothing | None |

### 4.2 The stages

| Stage | Closes the door? | To keep it open | Cost now |
|---|---|---|---|
| **0. Interfaces over a type former** | Only if the new header rule refused a field that binds a row, or a field whose type mentions `Effects`. Plain records accept both (`P32b`, `E1`) | One accept example: `E1` turned into an `interface` with an instance, with a pure and an effectful call through it | One example file (minutes) |
| **1. Std `Functor`, `Monad`, instances** | No, given the two rows above on order and on fields being std's functions | As above | None |
| **2. Generic functions and lemmas** | No. They are written against pure fields and stay correct. `E5` shows the generic `traverse` even serves as an effectful map with the right dictionary | Receiver-first, callback-last parameters | None |
| **3. Working out `f` from an instance** | A small risk **[inferred]**: the row rule sets a row unknown to empty when the type it meets "can never be a computation", and puts the comparison aside when that type is stuck on an unknown (docs/core.md, "Abilities", rows). An unsolved `?f t` must stay in the second group: `?f` could be solved later, and a generic effectful call leaves `CompIn ?e (?f ?b)` beside it | One test in stage 3: a call through an `E1`-style field with an effectful callback that leaves both `?f` and the row to be worked out | One test |
| **4. `<-` through the interface** | The trap is already in lawful-monad.md §4.6: projecting as operators do would type the call by the pure field and turn every effectful `<-` on `Option` into `E-ABILITY`. Its fix, **call the instance's definition by name and check the rest against that definition's own type**, is also exactly what keeps this door open: any instance whose `flatMap` is a row-polymorphic definition, std's or a program's, gets an effectful `<-` with no further work | Apply the by-name rule to every known instance whose field is a definition, not to a list of std types. Keep `let-arrow-effectful.sw` as its test (already planned) and add the same for a program's own type | One example |
| 4, generic code | With only a dictionary in scope the call has the field's pure type, so an effectful rest is `E-ABILITY`. Later, the effectful version can supply it (`flatMapIn`), and only programs that are errors today would change, so no hash moves | Nothing | None |
| **5. Erase type arguments of polymorphic fields** (finding 6) | It would, if done bluntly: a row argument is not a type argument. It decides at run time whether the function returns a value or a tree (`CompIn` by cases), so erasing it from a field breaks every call through a row-polymorphic field | Say so on finding 6's ticket: erase `[a: Type]`, keep `[e: Effects]` | A line on a ticket |

### 4.3 Summary of what to do now

Costs nothing:

1. Keep the approved fields pure; reserve no row parameter.
2. Fields receiver-first; std's instances use std's own row-polymorphic
   functions as fields.
3. Don't spend the names `mapIn`, `flatMapIn`, `Traverse`.
4. Stage 4's by-name rule applies to any known instance whose field is a
   definition.

Costs something, all small:

5. Stage 0: one accept example of an interface over a type former with a
   row-polymorphic field (`E1`).
6. Stage 3: one test with an effectful call that leaves `?f` unsolved.
7. Stage 4: one example of an effectful `<-` on a program's own type.
8. A note on finding 6's ticket: rows aren't erased.

---

## 5. Recommendation

Build stages 0 to 4 as approved, with §4.3's eight items added to their
briefs. Don't build an effectful interface now: nothing in the repo is
generic over a container *and* effectful, and the type's own `xs.map f`
covers every effectful use at a known type.

If it is ever wanted, the end state this note points at is:

- `Functor` and `Monad` unchanged.
- One interface above `Functor` with `mapIn` and the coherence law (law
  option (a)), instances for the finite containers only (§1.3).
- `flatMapIn` generic, not a field (`E7`); no effectful law for it beyond
  what coherence gives, since associativity is false at `List`.
- Per-handler lemmas (option (b)) where proofs need them, as std has for
  `List.map` under `Fail` today.
- Options (c) to (e) only if a client appears; (c) would first need a way
  for a program to prove a fact for every row.

That is a sketch to show the door is open, not a design to approve.

---

## 6. Questions for Matt

The orchestrator numbers them.

1. **Keep `Functor` and `Monad` with pure callbacks as approved (D3961),
   with no row parameter reserved in their fields; an effectful version, if
   ever built, would be a separate interface above `Functor`?** [rec: yes]
   The alternative, rows in `Monad`'s own fields, shuts out parsers and
   state monads and makes associativity false at `List`.
2. **After stage 4, should `let p <- e` accept an effectful rest on any type
   whose instance's `flatMap` is a row-polymorphic function, as it does on
   `Option` and `Result` today, though the instance's laws are proved only
   for pure callbacks?** [rec: yes] It falls out of the by-name rule stage
   4 needs anyway; the alternative is to allow it for std's types only and
   refuse it for a program's own, which is a special case with no benefit.
   Needed only before stage 4.

Calls made here, reversible: §4.3's items 5 to 8 go into the stage briefs
(the orchestrator's); the working names `mapIn`, `flatMapIn`, `Traverse`.

---

## 7. What was not verified

- **Eff:** how its library types an effectful `map`, and whether any laws
  are stated. The two abstracts fetched ([P1], and Bauer and Pretnar's
  "Programming with Algebraic Effects and Handlers",
  https://arxiv.org/abs/1203.1539) say nothing on either.
- **Frank:** only the abstract was read; its `map` signature wasn't.
- **Koka:** the book's "Polymorphic effects" section wasn't reached (the
  page is too long for the fetch); the signatures are from the library
  source.
- **Unison:** the signature is from a search result's summary of the docs
  page [U1], not from the page text itself.
- **Haskell:** the laws were quoted by the fetch tool from the page;
  [J1]'s claim (traversable types are the finitary containers) is from its
  abstract as summarised, not the paper.
- **Not probed in Stitchwort:** a `Partial` callback through a
  row-polymorphic field (§1.2); that std can prove `E5`'s three laws by
  cases on the row; that `map`'s composition fails the way `flatMap`'s does
  (`E3` measures `flatMap` only); the stage 3 risk in §4.2; an actual
  `interface` with a row-polymorphic field (stage 0 isn't built, so every
  probe is a record with the dictionary passed by hand); the generated
  JavaScript for a call through a row-polymorphic field (the tests ran, on
  the default route only).
- The release binary used is the main checkout's; which commit it was
  built from wasn't checked (`main` was at `428b9b19b`).

## 8. Sources

Fetched 10 December 2026.

- [K1] Koka, `lib/std/core/list.kk`: https://github.com/koka-lang/koka/blob/master/lib/std/core/list.kk
- [U1] Unison docs, "Reading Unison type signatures": https://www.unison-lang.org/docs/fundamentals/values-and-functions/reading-type-signatures
- [F1] Lindley, McBride, McLaughlin, "Do be do be do" (abstract): https://arxiv.org/abs/1611.09259
- [L1] Lean 4, `Init/Data/List/Control.lean`: https://github.com/leanprover/lean4/blob/master/src/Init/Data/List/Control.lean
- [L2] Lean 4, `Init/Data/List/Monadic.lean`: https://github.com/leanprover/lean4/blob/master/src/Init/Data/List/Monadic.lean
- [L3] Lean 4, `Init/Control/Lawful/Instances.lean`: https://github.com/leanprover/lean4/blob/master/src/Init/Control/Lawful/Instances.lean
- [M1] Mathlib, `Mathlib/Control/Traversable/Basic.lean`: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Control/Traversable/Basic.lean
- [H1] Haskell base 4.22.1.0, `Data.Traversable`, "Laws": https://hackage-content.haskell.org/package/base-4.22.1.0/docs/Data-Traversable.html
- [I1] Idris 2, `Prelude/Interfaces.idr`: https://github.com/idris-lang/Idris2/blob/main/libs/prelude/Prelude/Interfaces.idr
- [S1] F*, `ulib/FStar.List.fst`: https://github.com/FStarLang/FStar/blob/master/ulib/FStar.List.fst
- [P1] Plotkin and Pretnar, "Handling Algebraic Effects" (abstract): https://arxiv.org/abs/1312.1399
- [J1] Jaskelioff and Rypacek, "An Investigation of the Laws of Traversals" (abstract): https://arxiv.org/abs/1202.2919

In this repo: docs/proposals/lawful-monad.md (§4.1 to §4.6, §6, §8, §9),
docs/proposals/effect-polymorphism.md (design C),
docs/proposals/effect-laws-without-quot-sound.md, docs/core.md
("Abilities"), `crates/elab/src/std/core/Effect.sw`,
`crates/elab/src/std/Effect/Laws.sw`, `crates/elab/src/std/Fail/Fail.sw`,
`crates/elab/src/std/State/State.sw`, `crates/elab/src/interfaces.rs:2655`
(`method_call`, the projection stage 4 must not copy as it is),
`crates/elab/src/scope.rs`, `crates/elab/src/rows.rs`,
`crates/elab/src/autobind.rs`, `crates/elab/src/check.rs`.
