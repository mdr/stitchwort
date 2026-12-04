# Interfaces over type formers: `Functor`, `ToList`, and universes (SW-6038)

**Status:** research note, 4 December 2026. Paper only: nothing was built
or run. Claims about the compiler are from reading the source at
`0c76048cb` (file and line given) or from the probes that
[lawful-monad.md](lawful-monad.md) ran on 30 November (marked **[probed,
SW-5309]**). Counts are from `grep` over the repo (§4, **[measured]**).
Claims about other languages are from pages fetched today (§7); anything
from memory is marked **unverified**.

## In short

Matt asked (4 Dec): "If type classes can't express things like Functor,
that feels like it would be nice to be able to make that work. What is it,
higher kinded types?"

- **Yes, that is what it is called**: an interface whose parameter is a
  type former such as `List` or `Option` (`f: Type → Type`), not a type.
  Stitchwort already has such parameters on functions and records. What
  refuses `Functor` is one rule in the elaborator's interface code, not
  the kernel.
- **The universe worry in interfaces.md §5.15 turns out not to block
  anything.** A `Functor` dictionary lives in `Type 1`, and the kernel
  accepts that record today. The only loss from having no universe
  polymorphism is that such a dictionary can't be stored in a `List` or a
  pair, which nothing needs. Neither cumulativity nor universe
  polymorphism is needed, and cumulativity wouldn't even help. **No
  kernel change, no docs/core.md change, no soundness work.**
- **`Functor` is not the right tool for "what does `..` spread".** `Set`,
  `Map`, `Bag` and `Text` are not `f a` for a plain `f: Type → Type`
  (`Set` and `Map` carry an ordering; a `Map` lists pairs; a `Text` lists
  `Char`s). The interface that covers all of them is over the *container
  type*, with the element type determined by it: `ToList (c: Type) (item:
  Type)`. That one lives in `Type 0`. It needs the other half of D174
  lifted: a second interface parameter, in a limited form. Lean's
  `for … in` works exactly this way.
- **What programs would gain is modest today** (§4): no definition in
  `aoc/`, `games/`, `tools/` or std is generic over a container; 8 spreads
  or comprehension sources in `aoc/` end in `.toList`. The gain is one
  rule in place of compiler special cases, and room for user types.
- **Recommendation:** (1) `ToList` with a determined second parameter, and
  `..e` and comprehension sources go through it (feeds SW-6037); (2) then
  interfaces over type formers as lawful-monad.md's stage 0 already
  specifies (SW-5309 is waiting in review for that decision); (3) no
  universe work.

## 1. What fails today

### 1.1 `interface Functor (f: Type → Type) = { map: … }`

It is refused by the elaborator, before the kernel sees anything.
`check_interface_header` (`crates/elab/src/interfaces.rs:191-216`)
requires exactly one parameter whose type is `Type`, and the interface
itself in `Type`; otherwise:

```
E-INTERFACE-SHAPE: an interface has one parameter, a type: `interface Functor (a: Type) = { … }`
note: interfaces with several parameters, or over type constructors, aren't supported
```

Writing `: Type 1` on it fails the same check (`sort != Type(0)`).
**[probed, SW-5309: P01, P03]**. This is D174 (interfaces.md), by design.

Behind that rule, in the order a user would meet them
(**[probed, SW-5309]** unless a line number is given):

| Step | Result |
|---|---|
| The same thing as a plain record, `type Functor (f: Type → Type): Type 1 = { map: … }` | Checks (P02). The kernel's rule is only that a field in `Type i` needs the record in `Type j`, `i ≤ j` (docs/core.md, "Universe constraint"); `map`'s type quantifies over `Type`, so it is in `Type 1`, and so is the record. Without `: Type 1` it would be the kernel's `E-UNIVERSE` |
| Instances and generic functions with the dictionary passed by hand, laws as proof fields, generic lemmas | Check; no axioms (the `Monad` probe, P41) |
| `Functor Option` | `E-ARITY`: a type's name can't be written without its arguments (`Term::Data` is "a data type applied to all of its parameters", `crates/core/src/term.rs:231`). `Functor (a => Option a)` works (P10, P11) |
| `instance …: Functor (a => Option a)` | `E-INSTANCE-HEAD` (P22). `register_instance` wants the argument to evaluate to a data type applied to distinct variables (`interfaces.rs:486-498`); a lambda isn't one |
| A generic call that doesn't name `f`: `join (Some (Some 3))` | `E-TYPE-MISMATCH`, "expected `_f (_f _a)`" (P20, P21): the unifier doesn't split `Option (Option _)` into `?f` and `?a` |
| A list of dictionaries, `List (Functor …)` | `E-UNIVERSE` (P33): `List`'s parameter is a `Type`, and the dictionary's type is in `Type 1` |
| JavaScript | Runs. Law fields are erased; the type arguments of a polymorphic field are not, so a call through a dictionary is `Monad.flatMap(d)(undefined)(undefined)(x)(k)` (P38; already a ticket from SW-5309) |

So the kernel is not in the way at all. Everything refused is refused by
the elaborator's interface machinery, and lawful-monad.md §4.5 lists the
four things it has to learn (header, instance heads under a lambda, the
bare-name spelling, working out `f`).

### 1.2 `interface ToList (c: Type) (a: Type) = { toList: c → List a }`

The same error, `E-INTERFACE-SHAPE`, from the same check: two parameters.
`examples/reject/interface-shape.sw` is this case (`Convert (a: Type) (b:
Type)`). So it hits the several-parameters non-goal, not a universe
limit: the record `{ toList: c → List a }` is in `Type 0`.

The search code assumes one argument throughout: `interface_goal`
(`interfaces.rs:850`) only recognises an interface applied to exactly one
argument, `register_instance` reads `args[0]`, and `attempt` matches
candidates on that one argument (8 such sites in `interfaces.rs`, 29
callers of `interface_goal`/`is_interface` across the elaborator,
**[measured]** by grep). Not read: whether each of those 29 needs a
change or just passes the goal along.

A one-parameter spelling with the element type as a *field*, `interface
ToList (c: Type) = { Item: Type, toList: c → List Item }`, is also
refused today: a field of type `Type` puts the record in `Type 1`, and
the header check wants `Type`.

### 1.3 What the compiler does for spreads and comprehensions today

- A list literal's `..xs` is checked against the literal's own list type
  (`crates/elab/src/check.rs:8336`), so only a `List` spreads; a
  `NonEmptyList` literal is handled separately (`check.rs:7268`).
- A comprehension source that is a `NonEmptyList` is read through its
  `toList`, by name: `through_to_list` (`crates/elab/src/dot.rs:610`)
  compares the source's type with `Std.NonEmptyList` and applies
  `Std.NonEmptyList.toList`. Anything else must be a `List`.

Both are the compiler knowing two type names. D3958 adds `Option` to the
spread side, which would be a third.

## 2. Options

### (a) Interfaces in `Type 1` over `Type 0` formers, no kernel change

Allow `interface I (f: Type → Type)`, the interface in `Type 1`. This is
lawful-monad.md's stage 0, already designed; in brief:

- **Kernel:** nothing. The record, its instances and generic definitions
  over it check today (§1.1). docs/core.md needs no edit.
- **Elaborator:** the header rule; instance heads of the form `a => D v₁ …
  a … vₙ`, keyed by `D` as today, so "one instance per interface and type
  name" survives; `Functor Option` as a spelling; and solving `?f ?a`
  against `D args` by looking up `I`'s one instance for `D` (no guessing).
  `auto` arguments need nothing for the universe: an `auto` parameter is
  a function parameter, and a function's type may be in any universe
  (docs/core.md: a signature "is checked to be a type, in any universe").
- **Erasure and JS:** a dictionary is an ordinary record at run time; `f`
  itself is a type former, erased. The known cost is the un-erased type
  arguments of polymorphic fields (§1.1, ticketed). At a known type,
  projection gives the direct call.
- **Hashing:** new declarations only. Nothing existing changes its term.
- **What the missing universe polymorphism costs here:**
  1. A dictionary can't go in a `List`, `Option`, pair or any `Type 0`
     record field (P33). No use of that is known.
  2. `Functor` covers only formers of `Type 0` types. A container of
     types (`List Type` doesn't exist either) is out. No use known.
  3. A theorem about all functors is at one level, as `Quot.funext` has a
     separate `funext1` (docs/core.md, "The library (step 1.4)").
- **What it can't cover, whatever the universes:** `Set` (`map` needs
  `Ord` on the result), `Map k` and `Bag` (an `auto` ordering parameter
  after the element type, so the former isn't `Type → Type`;
  lawful-monad.md §4.7 "not probed"), `Text` (not a former at all), and
  `Map`'s listing as pairs.

### (b) Cumulativity (`Type 0` things are also `Type 1` things)

- **It doesn't solve the problem.** Cumulativity lets a small type be
  used where a large one is expected. The limit in (a) is the opposite: a
  large thing (a dictionary in `Type 1`) where a small one is expected
  (`List`'s parameter). `List (Functor f)` stays ill-typed with
  cumulativity; only universe polymorphism (a `List` at each level)
  fixes it.
- **Kernel:** a real change to the trusted core. Conversion `≡` becomes a
  one-directional subtyping check at every "infer, then compare" point
  (docs/core.md, "Typing"), function types become covariant in their
  result, and the data-type rules need a decision on whether `List Nat`
  at `Type 0` is a `Type 1` (Agda's flag stops short of that: "`List Set`
  is not a subtype of `List Set₁`" [A2]). docs/core.md's "Universes"
  section changes and it is soundness work (an Opus build with a Fable
  review).
- **Elaborator, erasure, JS:** unification gets inequalities between
  levels; nothing at run time.
- **Hashing:** terms keep their shape; types the kernel completes could
  differ where a level was coerced. A cache format bump at most.

### (c) Universe polymorphism

Definitions and data types take level parameters, as in Lean (`List.{u}`,
`class Functor (f : Type u → Type v) : Type (max (u+1) v)` [L1]).

- **Kernel:** the largest change of the four. Level variables and level
  expressions (`max`, `+1`) in `Sort`; every definition, data type and
  constructor carries level parameters and is instantiated at each use;
  the universe table for function types, the field constraint and the
  `Type 65535` ceiling (docs/core.md, "Universes") are all restated over
  expressions; conversion compares level expressions. All of docs/core.md's
  "Universes" and most of "Data types" change. Soundness work throughout.
- **Elaborator:** level metavariables and their inference; error messages
  that mention levels; std core rewritten to be polymorphic.
- **Erasure and JS:** none (levels are erased).
- **Hashing:** every std declaration's hash changes (a new binder kind),
  the cache format changes, all `hash_stability` snapshots are
  re-recorded. That is migration and doesn't count against it.
- **What it buys here:** only items 1 to 3 under (a), none of which a
  program has needed. Note that Lean's own `Functor.map` is `{α β : Type
  u} → (α → β) → f α → f β` [L1]: both types at one level even with
  polymorphism, so polymorphism doesn't make a `Functor` fully general
  either.

### (d) Something narrower for spreads

Three forms. None touches the kernel or docs/core.md.

**(d1) An interface over the container type, with a second parameter the
first one determines.**

```
interface ToList (c: Type) (item: Type) = { toList: c → List item }

instance Set.instToList: ToList (Set k [ord := o]) k := { toList = Set.toList }
instance Map.instToList: ToList (Map k v [ord := o]) (k, v) := { toList = Map.toList }
instance Option.instToList: ToList (Option a) a := { toList = Option.toList }
```

- The rule: an interface may have further parameters after the first; an
  instance is found from the **first** alone, exactly as today (its type
  name), and the instance then *gives* the others. So one instance per
  (interface, type name) still holds, a container has one element type,
  and nothing about search order, orphans or overlap changes. This is
  Lean's `outParam`: `class ForIn (m) (ρ : Type u) (α : outParam (Type
  v))`, the class behind `for x in xs`, is over the collection type `ρ`
  with the element type as an output [L3].
- **Elaborator:** the header rule; the goal carries more than one
  argument; an instance head checks the first argument as today and lets
  the later ones be any type built from the head's variables; after an
  instance is chosen, its later arguments are unified with the goal's.
  The record is in `Type 0`.
- **Erasure, JS, hashing:** as any interface today. At a known type the
  method projects to the direct call (`Option.toList e`), the term a user
  would have written by hand.
- Generic code reads well: `def total [auto ToList c Nat] (xs: c): Nat`.

**(d2) One parameter, the element type as a field.** `interface ToList
(c: Type) = { Item: Type, toList: c → List Item }`, in `Type 1` (a field
of type `Type`; the kernel accepts such records, as `type Box: Type 1 = |
MkBox (t: Type)` in `examples/accept/universes.sw`). Only the header rule
changes; search is untouched. `Item` is erased (it is a type). The cost is
in use: generic code can't say "a container of `Nat`" without an equation
(`[auto t: ToList c] (same: t.Item = Nat)`), and goals in generic proofs
show `t.Item`. Whether conversion unfolds `Set.instToList.Item` to `k`
everywhere inference needs it was not probed.

**(d3) The `toList` naming convention.** `..e`, and a comprehension
source, of a type that isn't a list is read as `e.toList` by dot
notation, generalising `through_to_list`. No interface change at all. Ten
`toList` functions already exist in std (§4). Against it: it is a second
rule beside interfaces for "what a type supports" (interfaces.md §5.14
chose `Show` over the `toText` name for `${e}` for that reason); a type
opts in by a name instead of a declaration; and "anything listable" can't
be a parameter of a generic function.

| | Kernel / core.md | Elaborator | Covers `Set`, `Map`, `Text` | Generic code over it |
|---|---|---|---|---|
| (a) `Functor`/`Foldable` over `f` | none | header, lambda heads, solving `?f ?a` | no | yes |
| (b) cumulativity | yes, soundness work | level inequalities | n/a (doesn't address it) | n/a |
| (c) universe polymorphism | yes, largest; soundness work | level inference | n/a | adds dictionaries in containers |
| (d1) `ToList c item` | none | several-parameter goals, determined ones | yes | yes |
| (d2) `ToList c` with `Item` field | none | header only | yes | awkward |
| (d3) convention | none | one function | yes | no |

## 3. What other languages do

- **Lean 4.** Universe-polymorphic, not cumulative: "Lean's universes are
  not cumulative; a type in `Type u` is not automatically also in `Type
  (u + 1)`" [L2]. `class Functor (f : Type u → Type v) : Type (max (u+1)
  v)`, with `map : {α β : Type u} → (α → β) → f α → f β` [L1]: the class
  is one level above its container's elements, as it would be here, and
  `ULift` exists to move a type up by hand [L1, L2]. Iteration is not
  built on `Functor` or a `Foldable`: `for … in` uses `ForIn`, a class
  over the collection *type* with the element type an `outParam` [L3];
  `Insert`, `Singleton` and `Sep` have the same shape [L3].
- **Agda.** Universe-polymorphic; the standard library's `record
  RawFunctor (F : Set ℓ → Set ℓ′) : Set (suc ℓ ⊔ ℓ′)` [A1]. Cumulativity
  is an option (`--cumulativity`, since 2.6.1), limited to universes
  themselves, with a level-solving heuristic the manual calls
  "experimental and … subject to change" [A2].
- **Idris 2.** `interface Functor f where map : (func : a -> b) -> f a ->
  f b`, and a `Foldable t` whose methods include `toList : t elem -> List
  elem` [I1]. It has no universe question to answer because "Idris 2
  currently implements `Type : Type`" [I2] (the FAQ says this "will not be
  the case forever"). That this makes the logic inconsistent is the
  standard result, **unverified** here against a source. Not a route for
  a language whose proofs are trusted.
- **Rocq.** Definitions are monomorphic by default, each fixing a global
  level, and universe polymorphism is opt-in per declaration (the flag
  "is off by default"); polymorphic inductive types can additionally be
  declared cumulative [R1]. That `Type i ≤ Type j` holds for plain
  universes in Rocq is **unverified** (from memory; the fetched page
  covers only the polymorphic extension).
- **Haskell, Rust (unverified, from memory):** Haskell's `Foldable` is
  over the former and so can't have a `Text` instance (the
  `mono-traversable` package exists for that), and `Set` is `Foldable`
  but not a `Functor`; Rust's `IntoIterator` is over the collection type
  with an associated `Item`, the shape of (d2).

**What this shows.** The two systems with a sound universe hierarchy both
pay for `Functor` with a class one level up, as option (a) would, and
both needed polymorphism for *other* reasons (a library reused at many
levels). And the language closest to Stitchwort's design did not use a
type-former class for iteration: it used (d1).

## 4. What programs here would gain **[measured]**

`grep` over `*.sw` at `0c76048cb`; regex counts, so read them as close
estimates. Sizes: `aoc/` 740 files, 73,976 lines; `tools/` 197 files,
108,700 lines; `games/` 29 files, 3,367 lines; std 177 files, 82,250
lines.

**Code generic over a container.** Definitions with a parameter `f: Type
→ Type` (or `m`, `t`, `c`) in `aoc/`, `games/`, `tools/` and std: **0**.

**The same operation defined per container in std** (distinct `def
T.op`): `map` 14 (`List`, `NonEmptyList`, `Option`, `Result`, `Either`,
`Array`, `Vec`, `Map`, `Set`, `Stream`, and four internal ones), `toList`
10, `any` 10, `all` 10, `count` 8, `size` 8, `isEmpty` 8, `filter` 7,
`contains` 7, `sum` 5, `length` 4, `flatMap` 4, `filterMap` 3. A `Functor`
would not remove these: each is the container's own implementation, and
`xs.map f` already finds it by dot notation.

**Lemmas per container in std.** 1,856 theorems are in the ten container
namespaces (`List` 1,140, `Map` 200, `Set` 109, `NonEmptyList` 100,
`Stream` 82, `Bag` 71, `Vec` 57, `Option` 52, `Array` 34, `Result` 11), of
5,252 in std.

- 91 lemma names occur in two or more of those namespaces; 59 lemmas
  outside `List` share their name with a `List` lemma.
- Functor laws: `mapMap` three times (`List`, `Option`, `Result`),
  `mapId` twice; `getMap` five times. A lawful `Functor` would state
  these once and still need each proved per instance: about 5 statements
  saved.
- **132 "bridge" lemmas** relate a container's operation to the same
  operation on its `toList` (`NonEmptyList` 53, `Map` 33, `Vec` 16, `Set`
  14, `Array` 9, `Bag` 4, others 3): `NonEmptyList.anyToList`,
  `Vec.lengthToList`, `Map.toListFilter`. This is the real duplication,
  and it is about `toList`, not `map`. A `ToList` interface with generic
  operations defined through it (`ToList.any c p := (toList c).any p`)
  would make such facts hold by definition, but only for operations a
  container doesn't implement its own way; how many of the 132 that is
  was not counted.

**Call sites.**

| | `.toList` | followed at once by a list operation | conversions (`Set.fromList`, `.toSet`, `.toMap`, …) | spread of a `.toList` | comprehension source ending `.toList` |
|---|---|---|---|---|---|
| `aoc/` | 1,046 | 88 | 197 | 2 | 6 |
| `tools/` | 215 | 24 | 0 | 0 | 1 |
| `games/` | 11 | 1 | 0 | 0 | 0 |
| std | 1,559 | 53 | 269 | 5 | 3 |

After `.toList`, the operations in `aoc/`, `games/` and `tools/` are
`map` 35, `length` 32, `take` 28, `drop` 20, `all` 16, `getOr` 15, `head`
13, `flatMap` 10.

**Reading.** The direct saving for spreads and comprehension sources is
small: 9 sites outside std. The 113 `.toList.op` sites would shrink only
if std also grew generic operations over `ToList`. So the case for a
`ToList` interface is not lines saved; it is that `..` and `for` get one
rule that user types can join, in place of a growing list of type names
inside the compiler (`List`, `NonEmptyList`, now `Option`). The case for
`Functor` is the one Matt made on SW-5309: lawful interfaces over
containers as a test of the language, not present demand.

## 5. Recommendation

1. **Spreads and comprehension sources go through `ToList (c: Type)
   (item: Type)`, option (d1).** It covers every std container, stays in
   `Type 0`, needs no kernel change, keeps instance search a lookup, and
   is the design Lean arrived at for the same job. (d2) is the fallback if
   a second parameter is unwanted; (d3) if no interface change is wanted
   at all.
2. **Then interfaces over type formers, option (a)**, exactly as
   lawful-monad.md stage 0 specifies. It is independent of (1); the two
   share only the header check.
3. **No cumulativity and no universe polymorphism for this.** Neither is
   needed, (b) doesn't help, and (c) is the largest kernel change
   available for a benefit no program has asked for. Reopen (c) if a
   program needs a container of dictionaries, or if level-suffixed copies
   (`funext1`) multiply.

### How this feeds SW-6037 (what `..` spreads)

With (d1): in a list literal of type `List a`, `..e` where `e`'s type is
the literal's own list type elaborates as today (same terms, same
hashes). Any other `e: c` asks for `ToList c a` and elaborates as
`..(ToList.toList e)`, which at a known container projects to the
library function (`..e.toList` written by hand). A comprehension source
does the same, replacing `through_to_list`'s `NonEmptyList` test. D3958's
`..opt` is then `Option`'s instance, not a compiler case, and a user's
type joins by declaring an instance. A type with none gets
`E-INSTANCE-NONE` naming `ToList`.

Calls made here, reversible: std instances for `Option`, `NonEmptyList`,
`Array`, `Vec`, `Set`, `Bag` and `Map` (as pairs, what `Map.toList`
gives); **not** `Text` at first (a text silently spreading into `Char`s is
more likely a mistake than a wish); the name `ToList`, method `toList`,
so `xs.toList` and the interface agree.

### Stages

Agent-time estimates, from lawful-monad.md's stage sizes and the code
read here; no similar past lane was looked up.

| Stage | What | Model | Est. |
|---|---|---|---|
| 0 | A probe project like `docs/proposals/lawful-monad/`: `ToList` as a plain two-parameter record with instances passed by hand, to confirm the terms and what goals print; and (d2)'s `Item` field, to see whether conversion unfolds it. Decides nothing; removes the "not probed" marks below | Sonnet | 20 min |
| 1 | **Elaborator: an interface's further, determined parameters.** Header rule, goals with several arguments, instance heads, unifying the determined arguments after the lookup, errors. Accept and reject examples (`interface-shape.sw` changes meaning). docs/syntax.md, the guide's interfaces page; both formatters only if syntax changes (it shouldn't) | Opus | 60 min |
| 2 | **Std: `ToList` and its instances**, API docs | Sonnet | 20 min |
| 3 | **`..e` and comprehension sources through `ToList`** (SW-6037). Must show `hash_stability` unchanged for existing programs. Guide and syntax docs; the self-hosted formatter is unaffected (no new syntax) | Opus | 45 min |
| 4 | Later, on merit: generic operations over `ToList` with their lemmas, retiring bridge lemmas they make definitional | Sonnet | |
| F | Interfaces over type formers: lawful-monad.md stages 0 to 4, unchanged | as there | as there |

## 6. Questions for Matt

**D3960: Should what `..` spreads, and what a comprehension reads from, be
decided by a `ToList` interface?** [rec: yes]
- *The problem.* Today the compiler knows by name which types can be
  spread or looped over (`List`, `NonEmptyList`, and `Option` once D3958
  lands). Each new one is a compiler change, and a program's own
  collection type can never join.
- *The change.* One std interface, `ToList`, says "this type can be read
  as a list of these items". `..e` and `for x in e` accept any type that
  has it. To cover `Set`, `Map` and the rest it needs interfaces to take
  a second parameter that the first determines (the container fixes its
  item type), which lifts half of D174 in a limited form.
- *What it should do.* `[..set]`, `[..opt]`, `[for x in bag => x * 2]` work
  with no `.toList`; a user type opts in with a three-line instance.
  Existing programs elaborate to the same terms. No kernel change.
  Estimated about 2.5 hours of lanes (stages 0 to 3). The measured saving
  in today's code is small (9 call sites outside std); the benefit is the
  single rule.
- *If no:* the cheaper alternative is the naming rule (d3), "anything
  with a `toList`", about one short lane, with no way to write code
  generic over listable things.

**D3961: Go ahead with interfaces over type formers (`Functor`, `Monad`),
as lawful-monad.md proposed?** [rec: yes, after D3960's stages]
- *The problem.* `interface Functor (f: Type → Type)` is refused. This
  is "higher-kinded types". It was deferred (D168) partly over a universe
  worry.
- *The change.* The elaborator learns interfaces whose parameter is a
  type former. This note's finding: the universe worry is harmless (the
  kernel already accepts everything involved), so the work is elaborator
  only, as lawful-monad.md's stages 0 to 4 lay out. That note's own
  questions (SW-5309, still in review) cover the details.
- *What it should do.* `Functor` and a lawful `Monad` in std with
  `Option`, `Result`, `List` instances; generic lemmas proved once. No
  present program needs it (0 definitions generic over a container,
  measured); the value is the one you named on 30 Nov, a test of lawful
  abstractions.

**D3962: Leave the universes as they are (no cumulativity, no universe
polymorphism)?** [rec: yes]
- *The problem.* interfaces.md gave the universes as a reason `Functor`
  couldn't work well.
- *The change.* None. Cumulativity doesn't address the limit, and
  universe polymorphism (the Lean and Agda answer) is the largest kernel
  change on offer, soundness work throughout.
- *What it should do.* The one thing given up: a `Functor` or `Monad`
  dictionary can't be stored inside a list, pair or record field. Revisit
  if a program needs that.

## What was not verified

- Nothing was run. §1.1's results are lawful-monad.md's probes of 30
  November, at `3fb8873e5`, not re-run at today's `main`.
- (d1): that the 29 callers of the single-argument interface test need
  only local changes; that unifying determined arguments after the lookup
  interacts cleanly with the "wait while blocked" rounds in `auto.rs`
  (not read).
- (d2): that conversion unfolds an instance's `Item` field wherever
  inference needs it.
- (a): `Map k` and `Vec n` heads (an `auto` parameter, an index) as
  functor instances.
- Erasure of a `Type`-valued field and of `f` was taken from docs/core.md's
  rule ("a field is erased if its type is a proposition or a type
  former"), not from the erasure code.
- (b) and (c): consequences are reasoned from docs/core.md, not from a
  design; the hashing remarks especially.
- The bridge-lemma count is by name (`ToList`/`toList` in the lemma's
  name); how many would become definitional under generic operations was
  not counted.
- Other languages: the lines marked **unverified** in §3.

## 7. Sources

Fetched 4 December 2026.

- [L1] Lean 4, `Init/Prelude.lean` (`Functor`, `Monad`, `ULift`): https://github.com/leanprover/lean4/blob/master/src/Init/Prelude.lean
- [L2] Lean reference, "Universes": https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/
- [L3] Lean 4, `Init/Core.lean` (`ForIn`, `ForIn'`, `Insert`, `Singleton`, `Sep`): https://github.com/leanprover/lean4/blob/master/src/Init/Core.lean
- [A1] Agda standard library, `Effect/Functor.agda`: https://github.com/agda/agda-stdlib/blob/master/src/Effect/Functor.agda
- [A2] Agda manual, "Cumulativity": https://agda.readthedocs.io/en/latest/language/cumulativity.html
- [I1] Idris 2, `Prelude/Interfaces.idr`: https://github.com/idris-lang/Idris2/blob/main/libs/prelude/Prelude/Interfaces.idr
- [I2] Idris 2 FAQ: https://idris2.readthedocs.io/en/latest/faq/faq.html
- [R1] Rocq reference manual 9.0, "Polymorphic Universes": https://rocq-prover.org/doc/V9.0.0/refman/addendum/universe-polymorphism.html
