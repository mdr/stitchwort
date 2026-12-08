# Less boilerplate for "this record is that tuple, renamed" (SW-6302)

**Status:** design note, 8 December 2026. A paper lane: nothing in the tree
changed. Follows [multi-parameter-interfaces.md](multi-parameter-interfaces.md)
§6 (which added `Iso` and the `transport` functions, and said a `derive`
"should wait for evidence that transport isn't enough") and
[derived-instances-rethink.md](derived-instances-rethink.md) (what automatic
derivation costs, D3609 and D3669). Options are judged by where they end up
(D2303).

How claims are marked: **[measured]** run today with the main checkout's
release binary (built 8 December from `7d0994a21`), `check --no-cache`,
`STITCHWORT_TIMINGS=decls`, one run each, on probe files reproduced in the
appendix (steps are exact, milliseconds rough); **[read]** read in the source
at the place given; **[cited]** from a page fetched today, link in §9;
**[inferred]** reasoning, not run; **[estimated]** a number I expect;
**unverified** where a claim about another system could not be confirmed.

## 0. In short

**The problem.** Day 7's `Place = { x: Rat, y: Rat }` is a pair of rationals
with field names. To add, subtract, negate and scale places, the day writes
sixteen lines that say nothing about the puzzle
(`aoc/src/Aoc/Year2026/Day07/Day07.sw:48-63`):

```
type Place = { x: Rat, y: Rat }

def Place.iso: Iso Place (Rat, Rat) := {
  to = place => (place.x, place.y),
  from = pair => { x = pair.fst, y = pair.snd },
  fromTo = place => byComputing,
  toFrom = pair => byComputing
}

instance Place.instAdd: Add Place := Add.transport Place.iso

instance Place.instSub: Sub Place := Sub.transport Place.iso

instance Place.instNeg: Neg Place := Neg.transport Place.iso

instance Place.instVectorSpace: VectorSpace Place Rat := VectorSpace.transport Place.iso
```

Two different things are repeated here. The isomorphism is written out
although the compiler knows it (it is the type's declaration read as a
tuple). And the last line already contains the three before it:
`VectorSpace.transport` builds its `Neg` with `Neg.transport`, which builds
its `Sub`, which builds its `Add` (`std/Ring/VectorSpace.sw:115`,
`std/Iso/Iso.sw:63,76`); the three lines exist only because the compiler
insists on finding a `Neg Place` of its own to compare with.

**The change.** Two rules, no new syntax, no kernel change:

1. **Every record and one-constructor type gets `T.iso`**, its isomorphism
   with the tuple of its fields, proofs included, generated when the type is
   declared, as `==` and `<` are (D3609).
2. **An instance supplies the parent instances it contains, where the type
   has none.** `instance …: VectorSpace Place Rat` also gives `Neg Place`,
   `Sub Place` and `Add Place`, as the same dictionary's `neg`, `neg.sub`
   and `neg.sub.add`. A parent instance declared for the type still comes
   first, and must still agree.

**What it should do.** Day 7 becomes:

```
type Place = { x: Rat, y: Rat }

instance Place.instVectorSpace: VectorSpace Place Rat := VectorSpace.transport Place.iso
```

Sixteen lines to three, and the one line left says what is true: a place is
a vector space the way its pair is. Rule 2 helps every interface with
parents, not only transport. About 1.5 to 2 hours of agent time in three
lanes [estimated, §7].

**Not recommended now:** a `deriving … via` clause (it would shorten the one
remaining line, with new syntax in two parsers and two formatters), deriving
componentwise instances in the compiler (Rust's `derive_more`), and
generating every interface's `transport` function automatically (the
research-grade part of what Cubical Agda and Rocq's Trocq do). §4 says why.

Three questions for Matt are in §6.

## 1. What is boilerplate, and what the compiler already knows

| Lines of day 7 | What they say | Does the compiler know it? |
|---|---|---|
| `Place.iso` (7 lines) | A place is its two fields | Yes. Every constructor whose fields are all data already gets hidden helpers `T.%C%unpack` and `T.%C%pack` between it and its fields as nested pairs, for the derived `==` proofs (`derive_tuple_in`, `crates/elab/src/derive.rs:1185-1335`, built by SW-3719) **[read]**. Only the round-trip proofs and a public name are missing |
| `instAdd`, `instSub`, `instNeg` (3 lines) | The parents inside the vector space are the type's `+`, `-`, negation | Yes: they are `Place.instVectorSpace.neg`, `.neg.sub`, `.neg.sub.add`. In a function with `[auto space: VectorSpace d k]`, `x + y` already finds `space.neg.sub.add` by walking parent fields (`locals`, `interfaces.rs:1446-1497`, multi-parameter-interfaces.md §1) **[read there]**. Only global instances don't |
| `instVectorSpace` (1 line) | Places scale as pairs do | No. This is a choice (a `Range = { low, high }` is also a pair, and should not add) |

Without the three parent lines today **[measured, `p2.sw`]**:

```
[E-INSTANCE-SUPER] Error: the `Neg Point` inside `Point.instVectorSpace` (its `neg`) must be the
instance the compiler finds for `Neg Point`, but it can't find one
```

That is interfaces.md §5.8 (b): each parent path of a global instance must
be definitionally equal to the instance found for the parent. The rule
exists so every route to `Add Place` agrees; it was written when "found"
could only mean "declared separately".

**Transport is already as good as hand-written at check time.** With the
four lines above, these are all `byComputing` **[measured, `p1.sw` lines
14-16]**:

```
theorem Point.addIs ∀ (p q: Point): p + q = { x = p.x + q.x, y = p.y + q.y } := byComputing
theorem Point.scaleIs ∀ (c: Rat) (p: Point): VectorSpace.scale c p = { x = c * p.x, y = c * p.y } := byComputing
```

So multi-parameter-interfaces.md §6's worry that "proofs about `Place`
unfold through the iso" doesn't bite at a concrete type: the pair is
computed away. What is left of that worry is run time (a pair built and
taken apart per operation), which was not measured.

**Shapes whose iso checks by hand today** **[measured, `t1.sw`, `g1.sw`]**,
both round trips `byComputing`: three fields against `(Rat, Rat, Rat)`; one
field against the field's type (`Iso Metres Rat`); a positional constructor
(`| MkV2 (x: Rat) (y: Rat)`); a record of records, one level at a time (`Iso
Segment (Point, Point)`); a type parameter (`Iso (Box a) (a, a)`, and `Add
(Box a)` from `[auto add: Add a]` by `Add.transport Box.iso`). Carrying
`Point`'s vector space on to `Segment` could not be confirmed: it runs into
the bug in §8.

## 2. Deriving the isomorphism

### 2.1 What would be generated

For a type `T params` with exactly one constructor whose fields are all
data:

```
def T.iso: Iso (T params) (A0, A1, …, An)
```

- **The tuple** is the fields in declaration order, nested to the right as
  tuple syntax already nests (`(a, b, c)` is `(a, (b, c))`,
  `docs/syntax.md`), so the pair instances apply level by level
  (`Pair.instVectorSpace` on `(Rat, (Rat, Rat))` is found by ordinary
  search). One field gives the field's type itself, so every `new` type
  gets `GuardId.iso: Iso GuardId Nat`. No fields gives `()`.
- **`to`** reads the fields, **`from`** applies the constructor; they are
  today's `%pack` and `%unpack` without the `default` argument.
  **`fromTo`** matches the value once; **`toFrom`** is by pair eta. Both are
  checked by the kernel like any derived proof; nothing is trusted.
- **Nested records** are not flattened: `Segment.iso: Iso Segment (Point,
  Point)`. Instances on the inside are found by search, so `Segment` is a
  vector space as soon as `Point` is **[inferred; blocked today by §8's
  bug]**. A flattened form, when wanted, is
  `Iso.then` with a small `Iso.both` (an iso on each half of a pair), which
  std lacks today (§8).
- **Type parameters** become implicit parameters, as in `Box.iso` above.
- **Implicit fields** are fields: they take their place in the tuple.
  Leaving one out loses data, and the round trip fails **[measured: `MkSized
  [n: Nat] (items) (count)` against `(List a, Nat)` is `E-REFL`]**.
- **Proof fields and fields whose types depend on earlier fields**: no
  `T.iso`. The honest target is a dependent pair, and std has none in `Type`
  (`Exists` is a proposition; no `Sigma` or subset type found by grep
  **[read]**). The same condition already stops `%pack`/`%unpack` ("nothing
  is declared for a constructor … with an erased [field]", `derive.rs:1199`).
  Such a type keeps a hand-written `Iso` to whatever it is really like
  (often its data fields plus an invariant, which is not an iso to a tuple
  at all).
- **Several constructors, or indices**: no `T.iso`. A sum of products would
  need a sum type as the target and is the "universe of codes" that the
  rethink note looked at and advised against (§6.1 there, option G).
- **A member already called `iso`** (a field, or the module's own `def
  T.iso`): nothing is generated, as a module's own instance replaces the
  derived one (interfaces.md §5.11).

### 2.2 Three ways to offer it

**(1a) Always, for every eligible type** (recommended). No syntax. In the
spirit of D3609 ("every type has them") and D3669 (eager, and made cheap
rather than lazy). The functions exist already; the cost is two more
proofs per type.

**(1b) On request, with a clause on the type**: `type Place = { x: Rat, y:
Rat } deriving Iso`, or a `with` word as `new` types have (`with literals,
arithmetic`, D3829, D3832). New syntax for something with no choice in it:
there is one iso and it is always the same. It would be the language's
first `deriving` clause (derived-equality.md chose "visible without a
`deriving` line"), and both formatters and the self-hosted parser would
need it.

**(1c) On request, as a term**: a word like `byComputing`, say `byFields`,
that builds the iso where an `Iso T _` is expected: `VectorSpace.transport
byFields`. No declaration syntax, nothing generated for types that never
ask. But it is a new term form the elaborator must know, the iso gets
rebuilt and rechecked at each use, and it has no name to cite in a proof
(`Place.iso.toFrom`).

Generating `T.iso` lazily at its first mention is option A of the rethink
note under another name, turned down in D3669 (which declarations exist
would depend on what a program uses).

### 2.3 Cost **[measured by hand-written equivalents]**

A record of `n` `Rat` fields, the iso written as day 7 writes it, beside
what declaring the type already costs (all four derived instances):

| Fields | The type itself | `T.iso`, projections (`q.snd.snd.fst`) | `T.iso`, one tuple pattern |
|---|---|---|---|
| 2 | 82.5K steps, 6.6 ms | 1.0K, 0.7 ms | n/a |
| 4 | 172K, 14 ms | 5.5K, 0.7 ms | 3.6K |
| 8 | 373K, 29 ms | 58.9K, 5.6 ms | n/a |
| 16 | 1.15M, 94 ms | 857K, 118 ms | 231K, 17.5 ms |

At the sizes real records have (`aoc/`'s widest are 9 to 11 fields,
rethink §1) the hand-written shape is 1% to 16% on top of the type. But it
grows about 12 times per doubling, the same disease the rethink note found
in the derived proofs (chains of projections whose implicit arguments are
the remaining tail). A generated `T.iso` must not copy that shape: it
should be built as terms from the existing helpers, matching once, with a
step budget beside `derive_cost::derived_instances_of_wide_constructors_stay_cheap`
(SW-3719). Target: linear in the fields, at most 2% of the type's own
derivation at 16 fields **[my proposal; estimated reachable because
`%pack`/`%unpack` are already built this way and are a small part of the
type's row]**.

Std's import: about 150 eligible types at roughly 1K steps each would be
well under 1% of `import Nat`'s 14.6M steps (SW-3719's figure)
**[estimated; the count of eligible std types is a guess]**. The check cache
(rethink option D) covers it as it covers the rest.

### 2.4 Risks

- **Soundness: none.** A generated definition with kernel-checked proofs.
- **Name.** `T.iso` enters every eligible type's namespace. A type that has
  its own, different `iso` keeps it (§2.1). `iso` is the name the guide and
  day 7 already use for exactly this value.
- **Hashes.** No existing term changes; each eligible type gains one
  declaration, so hash snapshots that list a type's members are re-recorded
  once.

## 3. One instance line instead of four

### 3.1 What the rules say today

- **D4008** (built): a several-parameter interface's parents are about its
  first parameter: `neg: Neg d` inside `VectorSpace d k`.
- **D4009**: the vector type is the key and fixes its scalars.
- **D4010**: no instance for a bare type variable; an instance is for a
  type name, so finding one stays a lookup on `(interface, type name)`
  (`interfaces.rs:1370`).
- **R4** (multi-parameter-interfaces.md §5.1): a global instance's `auto`
  dictionary arguments are the ones search finds (the `Field Rat` inside
  `VectorSpace Place Rat` is `Rat.instField`).
- **interfaces.md §5.8 (b)**: each parent path of a global instance is
  definitionally equal to the instance found for that parent, checked at
  registration (`check_supers`, `interfaces.rs:939`).

None of them says the parent must be *declared separately*. That is a
consequence of the table having nothing else in it.

### 3.2 Options

**(3a) Search-time: when no `Add Place` is found, look through instances
of interfaces that have `Add` as an ancestor.** Rejected. Which child
interfaces exist depends on which modules are loaded, so the answer to "is
there an `Add Place`" could change when an unrelated module is imported,
and the lookup becomes a scan. It gives up fact (ii) of
multi-parameter-interfaces.md §2.

**(3b) Declaration-time: registering a child instance also registers its
parents, where missing** (recommended). When the signatures of a module's
instances are collected (rule 4 of interfaces.md §5.6, "all signatures
first"), for each instance `N: I (D vs)` and each parent path `p` of `I`
leading to an interface `P`:

- if the module declares an instance of `P` for `D`, or one is derived for
  it (`T.%instDecEq`, a `new` type's `T.%instAdd`), nothing changes: that
  one is the instance and `N.p` must agree with it, as today;
- otherwise a definition `D.%instP := N.p` is generated, with `N`'s own
  parameters and prerequisites, and registered under `(P, D)`. It is valid
  once `N` is.

The table still has one entry per key, written at declaration. Search is
unchanged. `check_supers` for `N` then compares `N.p` with a definition
that unfolds to `N.p`.

**(3c) The same, asked for**: `instance … := … with parents`, or a marker
on the interface. More to learn, for no extra safety: the explicit parent
line stays available and always wins.

**(3d) Keep the rule, improve the message.** `E-INSTANCE-SUPER`'s note
could print the missing lines to paste. The cheapest step, and worth doing
if (3b) is declined; it leaves the three lines in every file.

### 3.3 Coherence under (3b), case by case

- **Place also has its own `Add`** (written, derived, or from `with
  arithmetic`): it is the `Add Place`. Nothing is supplied for `Add`. The
  vector space's `neg.sub.add` must equal it by computation or the instance
  is `E-INSTANCE-SUPER`, as today. The supplied `Sub Place` is
  `N.neg.sub`, whose `add` is that same path, so it agrees too.
- **Two instances would each supply the same parent** (say a `VectorSpace
  Place Rat` and, one day, a `CommutativeRing Place`, both containing a
  `Neg Place`): refused, naming both, with the fix "declare `Neg Place`
  once; both must agree with it". Never chosen by order. (Call made; the
  alternative, accepting when the two compute equal, is friendlier and can
  come later.)
- **The instance's own body can't use what it supplies.** A literal that
  leaves out `neg` asks for a `Neg Place` (§5.8 (a)); the supplied one is
  `N.neg` itself, so it is not evidence there, and the error stays "no
  `Neg` instance for `Place`". §5.8 (b) already says "`N` itself is never
  evidence for its own check".
- **The orphan rule.** A supplied `Neg Place` is an instance of `Neg` for
  `Place` in the module of `N`, so that module must own `Neg` or `Place`.
  An instance of someone else's child interface for your type, declared in
  the interface's module, supplies nothing; the message then asks for the
  parent in the type's module, as today. So every `(P, D)` entry is still
  decided inside one module, before any use.
- **Derived instances come before supplied ones.** `Ord`'s parent `DecEq`
  is derived for every type, so an `Ord` instance never supplies it, and
  `Ord.fromCompare` (which fills `eq` from search) keeps working. Order:
  declared, then derived, then supplied.
- **Prerequisites are inherited, which can be more than needed.** `instance
  Box.instVectorSpace [auto field: Field k] [auto space: VectorSpace a k]:
  VectorSpace (Box a) k` would supply `Add (Box a)` needing `VectorSpace a
  k`, so `Box Nat` has no `+`. Whoever wants `+` for a `Box` of anything
  with `+` declares `Add (Box a)` with `[auto add: Add a]`, as today. The
  supplied instance's parameter `k` is "fixed by a prerequisite" (R3,
  SW-6054), which is allowed.
- **Named alternatives** (`def`, not `instance`) supply nothing.
- **Existing programs.** Any program that checks today declares every
  parent, so nothing is supplied and nothing changes.
- **R4 and determination** are untouched: the supplied instances are for
  one-parameter parents; the `field` argument plays no part.

What a reader loses: `place + other` works with no line that says `Add
Place`. The answer to "where does this `+` come from" is the instance's
name in hover and messages, `Place.instVectorSpace` (its `neg.sub.add`),
which is where a mathematician would look. Lean reads the same way; Haskell
and Rust chose the explicit line (§5).

### 3.4 Check-time cost

The four instance lines today **[measured, `w2.sw` to `w16.sw`]**:

| Fields | `instAdd` | `instSub` | `instNeg` | `instVectorSpace` | All four |
|---|---|---|---|---|---|
| 2 | 0.3K | 2.0K | 3.7K | 6.0K | 12K steps, about 1 ms |
| 4 | 0.8K | 6.3K | 11.6K | 17.7K | 36K |
| 8 | 2.1K | 23K | 42K | 61K | 129K, 7 ms |
| 16 | 6.7K | 101K | 181K | 252K | 541K, 38 ms |

Each body is one call, so nearly all of this is the parent comparison:
`instSub` unfolds two dictionaries to compare their `add`, `instNeg` three,
`instVectorSpace` four, each over records that grow with the fields
(about 4 times per doubling). Under (3b) the supplied parents are the
child's projections, so the comparisons are between a term and itself and
the three smaller rows go away **[inferred, not run]**. Cheap either way at
day 7's size.

## 4. Deriving an instance through the isomorphism

With §2 and §3 in, what remains is one line per interface:

```
instance Place.instVectorSpace: VectorSpace Place Rat := VectorSpace.transport Place.iso
```

This already is "deriving via": `transport` is an ordinary function, any
interface's author can write one, and the iso can be any iso, not only the
type's own (`Iso.then Place.iso somethingElse`). Three ways to go further:

**(2a) A clause that writes that line.** `type Place = { x: Rat, y: Rat }
deriving VectorSpace Rat`, defined as "the instance `I.transport T.iso`",
for any interface with a `transport` in its namespace. General, and reads
well. But it saves about 50 characters per instance, needs syntax in the
Rust parser, the self-hosted parser and both formatters (and a slice
decision for the self-hosted one, D3688), and hides the name `transport`
that a reader would search for. There is one real use in the repo (day 7;
the other twelve `.transport` mentions are std's own definitions, the
guide's example and one accept example **[read, by grep]**). **Not now.**
If records-as-vectors become common (a 3D day, the roguelike's positions),
this is the natural next step and nothing below blocks it.

**(2b) Componentwise instances generated by the compiler**, as Rust's
`derive_more` does: `add p q = { x = p.x + q.x, y = p.y + q.y }` with the
laws proved per field. The compiler would need a deriver per interface
(`Add`, `Sub`, `Neg`, `VectorSpace`, later `Mul`, …), each with generated
law proofs, and users' own interfaces could not join. What it would buy
over transport is that `p + q` computes to the componentwise record, and
§1 measured that transport already does. **Rejected.**

**(2c) Generate `I.transport` itself for every interface.** The real
hand-written bulk is not in day 7 but in std: `Add.transport` is 18 lines
of `calc`, `VectorSpace.transport` 40 (`std/Iso/Iso.sw:41-58`,
`std/Ring/VectorSpace.sw:114-153`), and every new interface that wants
transport needs another. The proofs are mechanical (remove the round
trips, apply the other side's law). A deriver over an interface's fields
could write them for interfaces whose fields are operations on the
parameter and equational laws. This is the first-order corner of what
univalent parametricity and the structure identity principle give in full
(§5). It is a real project (Opus, 3 hours or more, with a real chance of a
law shape it can't handle **[estimated]**) for four functions that exist.
**Wait** until a fifth and sixth are wanted (`Mul`, `CommutativeRing`,
`Field` for a wrapped number type would be the trigger).

So the recommendation for this section is: nothing new. The library
function is the mechanism.

## 5. Other systems

What each offers for "this type is that one, carry the structure over".
Details and links in §9; everything is **[cited]** unless marked.

| System | The iso between a record and its fields | An instance through an iso | Parents from a child instance |
|---|---|---|---|
| **Haskell (GHC)** | `Generic`: derived `from`/`to` with a `Rep` type; the round-trip laws are stated in the documentation, not checked [H5] | `GeneralizedNewtypeDeriving` and `DerivingVia`: the via type must be *coercible*, the same run-time representation [H1, H2], which a two-field record and a tuple are not (inferred from `Coercible`'s three rules [H3]). For records: `deriving (Semigroup, Monoid) via Generically (V4 a)` (base 4.17), only for classes someone gave a `Generically` instance [H5]; the `iso-deriving` package generalises "via" to any stated isomorphism, laws unchecked, "particularly useful for prototypes" [H6] | No: "T must be an instance of each of C's superclasses" (Haskell 2010 §4.3.2 [H4]). Default superclass instances were proposed around 2011 and discussed for years [H7]; not adopted as far as I found (unverified) |
| **Lean 4 / mathlib** | `proxy_equiv%` builds an equivalence between a non-recursive inductive type without indices and a type made of `Unit`, `Sigma`, `Sum`; used by `deriving Fintype`, not wired to algebra [L5] | `Equiv.add`, `Equiv.addCommGroup (e : α ≃ β) [AddCommGroup β] : AddCommGroup α`, `AddEquiv.module`: library functions, exactly `Add.transport` [L3]. `Function.Injective.commGroup`: operations on the source given first, the function supplies only the laws [L4]. Since 4.23 `deriving Module R` on a `def` works by unfolding it (the newtype case, not the record case) [L2]. No built-in handler is algebraic [L1] | Yes, for `extends`: "given a child class instance, synthesis will construct the parent" [L6]. `Module` takes its additive group as an instance argument instead, so that one is declared first. Mathlib's "forgetful inheritance" note is about the diamonds this creates and insists parents be the child's own data [L7, mathlib3 copy] |
| **Cubical Agda** | Records have eta by default [A3]; an iso to a product is written by hand, then `isoToPath` makes it an equality [A1] | Univalence: equal types have the same structures, by `transport`. The structure identity principle packages it [A2]. The paper that built it notes the transported operation is "very naive" (convert, operate, convert back) and defines a direct one beside it [A4] | Not looked at |
| **Idris 2** | idris2-sop's generic representation (cited in the rethink note) | None found; deriving is by elaborator scripts (`%runElab derive`), no clause [I1] (no exhaustive search) | Not looked at |
| **Rocq** | Pumpkin Pi finds the equivalence between a record and a nested tuple automatically and ports definitions and proofs across it; Coq 8.9, documentation "a bit out of date" [C3] | math-comp: `can_type`, `pcan_type`, `inj_type` aliases carry `eqType` (and more) along a cancellation lemma [C1]. Research: univalent parametricity [C4] and Trocq [C2] transfer definitions and theorems along equivalences, Trocq without the univalence axiom where it can | Hierarchy Builder generates the hierarchy's projections [C5]; details not checked (unverified) |
| **Rust** | None (no generic tuple view) | `#[derive(Add)]` from `derive_more` adds field by field [R2]; `newtype_derive`, `ambassador` delegate to one field [R3]. Per trait, by macro; no laws | No: supertraits "are required to be implemented" separately [R4] |
| **Scala 3** | `Mirror.ProductOf` and `Tuple.fromProductTyped`: the compiler supplies the tuple view of any case class [S1] | `derives TC` calls the type class's own `derived`, which is written once against `Mirror` [S1] | Not looked at |

**Reading.**

- *The iso for free* is common where there are no proofs (Haskell `Generic`,
  Scala `Mirror`) and rare where there are (Lean's proxy types, built for
  one purpose). Stitchwort can have both: free, and proved, because record
  eta makes the proofs trivial.
- *Through an iso*: the two proof systems with big algebra libraries (Lean,
  Rocq) both use plain library functions per structure, as std now does.
  Automatic transfer of any structure exists only with univalence or as
  research plugins. Haskell's built-in mechanisms stop at "same
  representation", which is the `new` type case, not the record case.
- *Parents from the child*: the languages without laws (Haskell, Rust) make
  you write each level; Lean, whose instances carry laws like Stitchwort's,
  gives parents from the child, and its library's main lesson is the one
  §5.8 (b) already enforces (every route to a parent agrees by
  computation).
- Transported operations are slow to run where they are not computed away
  (the Cubical paper says so of its own). Here they are computed away at
  check time (§1); run time is unmeasured.

## 6. Questions for Matt

**D4016: Give every record and one-constructor type its isomorphism with
the tuple of its fields, as `T.iso`, automatically?** [rec: yes]
- *The problem.* To use a record as the pair it is, day 7 writes seven
  lines for `Place.iso` that restate the type's declaration. Every such
  type would.
- *The change.* When a type with one constructor and only data fields is
  declared, `T.iso: Iso T (A0, A1, …)` is generated with its two proofs,
  like `==` and `<` are (D3609). One field gives the field's type (`Iso
  GuardId Nat` for a `new` type). A type's own `iso` replaces it. Types
  with proof fields or several constructors get none. No new syntax.
- *What it should do.* `Place.iso` exists without being written; day 7
  loses seven lines. Cost: under 2% on top of what declaring the type
  costs today, kept there by a step-budget test (estimated; the
  hand-written equivalent measures 1% at two fields and 16% at eight, so
  the generated one must be built more carefully than by hand).
- *If no:* the alternatives are a clause (`deriving Iso`, the language's
  first `deriving`) or a `byFields` term; I would then leave it
  hand-written until there are more uses.

**D4017: Let an instance supply the parent instances inside it, when the
type has none of its own, so one `VectorSpace` line gives `+`, `-` and
negation?** [rec: yes]
- *The problem.* `VectorSpace Place Rat` contains a `Neg Place`, which
  contains a `Sub Place` and an `Add Place`, but the compiler refuses the
  instance until each is also declared on its own line (`E-INSTANCE-SUPER`:
  "it can't find one"). Three lines that say nothing new, for every type
  and every interface with parents.
- *The change.* Declaring `instance …: VectorSpace Place Rat` also
  registers its `neg`, `neg.sub` and `neg.sub.add` as the `Neg`, `Sub` and
  `Add` instances for `Place`, unless the module declares (or derives)
  those itself; then they come first and must agree, as today. Two
  instances that would supply the same parent are refused. No new syntax;
  programs that check today are unchanged.
- *What it should do.* Day 7's four instance lines become one. `place +
  other` then works with no line naming `Add Place`; hover and messages
  point at `Place.instVectorSpace`. Lean does this; Haskell and Rust
  require the separate lines.
- *If no:* the error message prints the missing lines to paste (3d).

**D4018: Stop there: no `deriving … via` clause, the one line
`instance …: VectorSpace Place Rat := VectorSpace.transport Place.iso`
stays the way to say it?** [rec: yes]
- *The problem.* After D4016 and D4017 one line per interface is left. A
  clause on the type (`deriving VectorSpace Rat`) could write it.
- *The change.* None now. The clause is new syntax in two parsers and two
  formatters, for one real use in the repo.
- *What it should do.* Day 7 at three lines instead of sixteen with no new
  syntax to learn. Revisit when several application types want it.

Calls I made (reversible; say if any should be yours):

- The tuple is one level deep and nests to the right; nested records are
  not flattened.
- Implicit fields are components of the tuple; proof and dependent fields
  mean no `T.iso` (rather than an iso to the data fields with the proofs
  dropped, which would not be an iso).
- Order of instances: declared, derived, supplied. Two suppliers of one
  parent are an error rather than accepted when equal.
- A supplied instance is a generated definition `D.%instP`, not a new kind
  of table entry.
- No automatic `Add`/`VectorSpace` for records, with or without a marker:
  unlike `==`, whether a record adds is a choice (compare `with
  arithmetic`, D3832).
- Generating `I.transport` for every interface (2c) waits for more
  interfaces that need it.

## 7. Tickets to file (after the answers)

Agent-time estimates from similar lanes: SW-3719 (the `%pack`/`%unpack`
deriver and proofs, Opus) took 57 min; SW-6037 stage 1 (the last change to
instance registration, Opus) 19 min. Lane tests by name, one at a time.

| # | What | Model | Est. | Targeted tests | After |
|---|---|---|---|---|---|
| 1 | **`T.iso` for every eligible type** (D4016). In `derive.rs`, beside `derive_tuple_in`: `to`/`from` without `default`, `fromTo` by one match, `toFrom` by pair eta, built as terms; skipped when a member `iso` exists, for proof or dependent fields, several constructors, indices. `std/Iso/Iso.sw` must load before the first type that gets one, or `Iso` moves to core (the lane decides and says). Step-budget test: a 16-field record's `iso` under 2% of the type's row. Accept example (record, one field, `new` type, positional, parameters, nested); reject or absent cases shown. Guide page 05 and `docs/syntax.md` | Opus (generates kernel terms) | 45 min | the new examples by name; `derive_cost` budget tests; `examples/accept/iso-transport.sw`, `new-type.sw`; `hash_stability` prelude snapshot (re-recorded if members are listed) | D4016 |
| 2 | **Parents supplied by an instance** (D4017). `register_instance`/`validate_instance` in `interfaces.rs`: for each parent path with no declared or derived instance for the head, generate `D.%instP := N.p` and register it; valid when `N` is; `N`'s own body never resolves to it; two suppliers refused; orphan rule applied to the supplied key. Cache row if `InstanceInfo` changes. Messages name the supplier. Accept: one `VectorSpace` line; a declared parent that agrees; a parameterised instance. Reject: a declared parent that differs (`E-INSTANCE-SUPER` unchanged); two suppliers; a literal omitting the parent. `docs/guide/05-interfaces.md`, `docs/syntax.md`, interfaces.md "as built" | Opus (core language, D2506); the diff reviewed as a coherence change | 40 min | the new examples by name; `instance-diamond.sw`, `instance-ambiguous.sw`, `instance-context.sw` rejects; `examples/accept/iso-transport.sw`; `hash_stability` prelude | D4017 |
| 3 | **Use them**: day 7's `Place` to three lines; the guide's `Point` example and `examples/accept/iso-transport.sw` shortened (keep one example of a hand-written `Iso` for a type that isn't its tuple) | Sonnet or DeepSeek | 15 min | check of `Aoc.Year2026.Day07` only; the two examples by name | 1, 2 |
| 4 | **Bug (§8): a second type's `Add.transport` instance in the same file makes the first type's `VectorSpace` instance fail** with "can't find" its `Neg`. Independent of the answers | Opus or Sonnet (reproduce first, D-reproduce rule) | 30 min | the reproducer as a new accept example, failing before | none |

1 and 2 touch different files and can run together. Either alone already
helps: 2 alone leaves day 7 at nine lines, 1 alone at six.

## 8. Findings

- **A bug in instance validation [measured, `m1.sw`].** The repo's own
  `examples/accept/iso-transport.sw` content (a `Point` with its four
  transport instances) checks. Add, after it, a second record with only an
  `Add.transport` instance and `Point.instVectorSpace` fails with
  `E-INSTANCE-SUPER`: "the `Neg Point` inside `Point.instVectorSpace` … it
  can't find one", though `Point.instNeg` is declared three lines above it.
  Reproducer in the appendix. A guess at the cause, not checked: an
  instance is only used once marked `valid` (`interfaces.rs:1373`), and
  the extra instance changes the order in which the bodies are validated.
  Day 7 has one such type, so it doesn't meet it; a day with two vector
  types would. D4017 would hide it for this shape (the parents would be
  supplied), which is a reason to fix it first, not instead.
- **`Iso.both`** (an iso on each half of a pair, for flattening nested
  records) and an iso for `Pair`'s associativity are missing from
  `std/Iso/Iso.sw`. Small std additions, when a use appears.
- **`with arithmetic` is `Nat`, `Int`, `Float` only** (D3832). With `T.iso`
  for `new` types, `Add.transport Metres.iso` gives `+` for a `new Rat` in
  one line; worth a sentence in the guide's `new` types section when
  ticket 1 lands.
- **Run-time cost of transported operations** (a pair allocated and taken
  apart per `+`) is unmeasured. Day 7 is not hot there; a ticket to
  measure belongs with the first program that is.

## What was not verified

- Nothing was built. The generated `T.iso`'s cost (§2.3) is estimated from
  hand-written equivalents and from reading `derive_tuple_in`; the 2%
  target is a proposal.
- §3.4's claim that supplied parents make the comparisons free is
  inferred.
- §3.2's sketch of where (3b) goes in `interfaces.rs` is from reading
  `InstanceInfo`, the lookup and `check_supers`' head, not the whole of
  `register_instance`; in particular how a generated definition's
  parameters are copied from `N`'s, and how rule 4's "signatures first"
  pass orders it against derivation, were not read.
- The bug's cause (§8) is a guess; only the symptom was reproduced.
- The count of std types eligible for `T.iso` is a guess.
- Other systems: the web pages were read through a summarising fetcher, so
  quoted words should be checked against the link before being quoted
  again. Marked unverified in §5: the status of Haskell's default
  superclass instances; Hierarchy Builder's handling of parents. Not
  looked at: parents in Agda, Idris and Scala. The mathlib "forgetful
  inheritance" note was confirmed only in the archived mathlib3
  documentation.

## 9. Sources

Fetched 8 December 2026.

- [H1] GHC user's guide, generalised newtype deriving: https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/newtype_deriving.html
- [H2] GHC user's guide, deriving via ("The only restriction is that it is coercible with the original data type"): https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/deriving_via.html
- [H3] `Data.Coerce`: https://hackage-content.haskell.org/package/base-4.22.1.0/docs/Data-Coerce.html
- [H4] Haskell 2010 report §4.3.2: https://www.haskell.org/onlinereport/haskell2010/haskellch4.html
- [H5] `GHC.Generics` source (`Generic`'s laws, `Generically`): https://hackage-content.haskell.org/package/ghc-internal-9.1402.0/docs/src/GHC.Internal.Generics.html
- [H6] `iso-deriving`: https://hackage.haskell.org/package/iso-deriving
- [H7] "Superclass defaults", libraries list, August 2011: https://mail.haskell.org/pipermail/libraries/2011-August/016635.html ; a 2017 haskell-prime post still asking its status: https://mail.haskell.org/pipermail/haskell-prime/2017-June/004285.html
- [L1] Lean reference, deriving instances: https://lean-lang.org/doc/reference/latest/Type-Classes/Deriving-Instances/
- [L2] Lean 4.23.0 release notes (deriving for definitions by unfolding): https://lean-lang.org/doc/reference/latest/releases/v4.23.0/
- [L3] mathlib, transfer along an equivalence: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/TransferInstance.html and https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Module/TransferInstance.html
- [L4] mathlib, `Mathlib/Algebra/Group/InjSurj.lean`: https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Algebra/Group/InjSurj.lean
- [L5] mathlib, `Mathlib/Tactic/ProxyType.lean`: https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Tactic/ProxyType.lean
- [L6] Lean reference, class declarations: https://lean-lang.org/doc/reference/latest/Type-Classes/Class-Declarations/
- [L7] mathlib3 library notes, "forgetful inheritance": https://leanprover-community.github.io/mathlib_docs/notes.html
- [A1] Agda manual, Cubical: https://agda.readthedocs.io/en/latest/language/cubical.html
- [A2] `Cubical.Foundations.SIP`: https://raw.githubusercontent.com/agda/cubical/master/Cubical/Foundations/SIP.agda
- [A3] Agda manual, record types: https://agda.readthedocs.io/en/latest/language/record-types.html
- [A4] Angiuli, Cavallo, Mörtberg, Zeuner, "Internalizing Representation Independence with Univalence": https://arxiv.org/abs/2009.05547
- [I1] Idris 2, `Deriving.Show`: https://raw.githubusercontent.com/idris-lang/Idris2/main/libs/base/Deriving/Show.idr
- [C1] math-comp, `boot/eqtype.v`: https://raw.githubusercontent.com/math-comp/math-comp/master/boot/eqtype.v
- [C2] Cohen, Crance, Mahboubi, "Trocq: Proof Transfer for Free, With or Without Univalence": https://arxiv.org/abs/2310.14022
- [C3] Pumpkin Pi (Ringer et al., "Proof Repair across Type Equivalences"): https://github.com/uwplse/pumpkin-pi
- [C4] Tabareau, Tanter, Sozeau, "The Marriage of Univalence and Parametricity": https://arxiv.org/abs/1909.05027
- [C5] Hierarchy Builder: https://raw.githubusercontent.com/math-comp/hierarchy-builder/master/README.md
- [R2] `derive_more`, `Add`: https://docs.rs/derive_more/latest/derive_more/derive.Add.html
- [R3] `newtype_derive`: https://docs.rs/newtype_derive/latest/newtype_derive/ ; `ambassador`: https://docs.rs/ambassador/latest/ambassador/
- [R4] Rust reference, traits (supertraits): https://doc.rust-lang.org/reference/items/traits.html
- [S1] Scala 3 reference, type class derivation: https://raw.githubusercontent.com/scala/scala3/main/docs/_docs/reference/contextual/derivation.md

## Appendix: the probes

All run as `STITCHWORT_JOBS=2 STITCHWORT_TIMINGS=decls nice -n 19 stitchwort
check --no-cache FILE`, reading the `Main.…` rows.

- `p1.sw` lines 1-11 plus one of lines 14, 15, 16:
  `examples/accept/iso-transport.sw`'s `Point`, its iso and four instances,
  then one of the `byComputing` theorems of §1 (`(p + q).x = p.x + q.x` is
  the third). Each checks.
- `p2.sw`: the same with only the `VectorSpace` instance: §1's error.
- `t1.sw`: `Metres = { value: Rat }` against `Rat`, `V2 = | MkV2 (x: Rat)
  (y: Rat)`, `Box (a: Type) = { left: a, right: a }` with `instance
  Box.instAdd [auto add: Add a]: Add (Box a) := Add.transport Box.iso`; all
  check. `P3 = { a: Rat, b: Rat, c: Rat }` against `(Rat, Rat, Rat)` checks
  after `Point` (`p1.sw` to line 21).
- `g1.sw`: `Point` with its instances, then `Segment = { start: Point, end:
  Point }` and its iso: checks. `g2.sw` adds `Segment`'s four transport
  instances: `Point.instVectorSpace` then fails as in §8.
- `d1.sw`: `Sized (a: Type) = | MkSized [n: Nat] (items: List a) (count:
  Nat)` against `(List a, Nat)`: `fromTo` is `E-REFL`.
- `wN.sw`, N = 2, 4, 8, 16: `type WN = { f0: Rat, … }`, its iso written
  with projections (`from = q => { f0 = q.fst, f1 = q.snd.fst, … }`), and
  the four transport instances. §2.3 and §3.4.
- `vN.sw`, N = 4, 16: the same iso with `from = ((g0, g1, …)) => { f0 = g0,
  … }`. §2.3's last column.
- `m1.sw`, the bug of §8:

```
import Std (Add, Eq, Iso, Neg, Rat, Sub, VectorSpace)

type Point = { x: Rat, y: Rat }

def Point.iso: Iso Point (Rat, Rat) :=
  { to = p => (p.x, p.y), from = q => { x = q.fst, y = q.snd }, fromTo = p => byComputing, toFrom = q => byComputing }

instance Point.instAdd: Add Point := Add.transport Point.iso
instance Point.instSub: Sub Point := Sub.transport Point.iso
instance Point.instNeg: Neg Point := Neg.transport Point.iso
instance Point.instVectorSpace: VectorSpace Point Rat := VectorSpace.transport Point.iso

type Other = { a: Rat, b: Rat }
def Other.iso: Iso Other (Rat, Rat) :=
  { to = p => (p.a, p.b), from = q => { a = q.fst, b = q.snd }, fromTo = p => byComputing, toFrom = q => byComputing }
instance Other.instAdd: Add Other := Add.transport Other.iso
```

  Without the last line it checks; with it, `Point.instVectorSpace` is
  `E-INSTANCE-SUPER`.
