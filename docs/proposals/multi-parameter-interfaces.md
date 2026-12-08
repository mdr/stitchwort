# Interfaces with several parameters that need other interfaces: `VectorSpace` over any field (SW-6262)

**Status:** design note, 8 December 2026. Paper only: nothing was built or run. Claims about the
compiler are from reading the source at `cd1ae3bf4` (file and line given) and are marked
**[read]**; what follows from that reading without having been tried is marked **[inferred]**;
the three refusals in §1 were reported by the AoC 2018 session from the current binary
(**[reported]**). Claims about other languages are from pages fetched today (§10) unless marked
**unverified**. Options are judged by where they end up (D2303).

Builds on [interfaces.md](interfaces.md) (§5.2 instances, §5.5 search, §5.6 one instance per
type, §5.8 parents), [type-former-interfaces.md](type-former-interfaces.md) (option (d1): later
parameters the first determines, built as SW-6037), [ring-algebra.md](ring-algebra.md)
(`CommutativeRing`) and [interface-digest-cache.md](interface-digest-cache.md). It does not
repeat them.

## 0. In short

**The problem.** Matt wants "vector space in its generic form … moved to standard library". A
vector space involves two types, the vectors `d` and the scalars `k`, and its laws need to add
vectors and multiply scalars, so the interface has to be able to say "`k` is a field" and "`d`
has `+` and `-`". Today an interface with two parameters can say neither: it can't have a
parent (a field such as `field: Field k`), and it can't take an `auto` parameter. So std can't
state the four scaling laws at all, and `Aoc.Common.Linear` keeps a `Rat`-only copy.

**The change.** Three small rules in the elaborator's interface code, no new syntax, no kernel
change:

1. An interface with several parameters may have **parents, about its first parameter**
   (`neg: Neg d`), exactly as a one-parameter interface does today.
2. An interface may take **`auto` parameters** after its type parameters, each an interface of
   one of them: `interface VectorSpace (d k: Type) [auto field: Field k] = { … }`. This is the
   bracket a `type` already takes (`type Map (k v: Type) [auto ord: Ord k]`). The scalar field
   is asked for this way, not as a parent, so that two vector spaces over the same `k` are
   known to share one field; with a parent they aren't, and "a pair of vector spaces is a
   vector space" can't be proved (§3, option A).
3. An instance may have a parameter that **a prerequisite fixes** (the `k` in "`(a, b)` is a
   vector space over `k` when `a` and `b` are"). This is SW-6054, refused today.

Instances are still found by the first parameter's type name alone, one per interface and type
name. So the vector type comes first and determines its scalar field: `VectorSpace Place Rat`.

**What it should do.** std gets (estimates, nothing measured):

```
interface VectorSpace (d k: Type) [auto field: Field k] = {
  neg: Neg d,
  scale: k → d → d,
  scaleOne: ∀ (x: d) => scale Mul.one x = x,
  scaleMul: ∀ (p q: k) (x: d) => scale (Mul.mul p q) x = scale p (scale q x),
  scaleAdd: ∀ (p: k) (x y: d) => scale p (Add.add x y) = Add.add (scale p x) (scale p y),
  addScale: ∀ (p q: k) (x: d) => scale (Add.add p q) x = Add.add (scale p x) (scale q x)
}
```

with `Rat` as a space over itself, `scaleZeroLeft`/`scaleZeroRight` proved once for every
space, a pair instance, an `Iso` type with `transport` so day 7's `Place` gets its instances in
about 10 lines in place of about 45, and `Aoc.Common.Linear` re-typed over any `Field k`. Five
lanes, about 3 hours of agent time in all (§9); the first lands std `VectorSpace` in about 45
minutes.

One thing asked for is **not** in the design: `instance VectorSpace.instField [auto field:
Field k]: VectorSpace k k`, an instance for *every* type at once. It is refused by a fourth
rule the request didn't reach (an instance is for a type name), and lifting that rule gives up
"finding an instance is a lookup". std gets the same thing as a function, `VectorSpace.ofField`,
and each field type gets a one-line instance from it (§5, D4010).

## 1. What fails today

The wanted shape, from the AoC session:

```
interface VectorSpace (k d: Type) = {
  field: Field k,
  neg: Neg d,
  scale: k → d → d,
  …laws…
}
instance VectorSpace.instField [auto field: Field k]: VectorSpace k k := …
```

| What is written | What the compiler says | Where |
|---|---|---|
| `field: Field k` (or `neg: Neg d`) as a field of a two-parameter interface | `E-INTERFACE-SHAPE`: "`VectorSpace` has 2 parameters, so it can't have a superclass … only an interface with one parameter can have superclasses; ask for the other interface as an `auto` parameter where it's used instead" **[reported; read]** | `check_interface_field`, `crates/elab/src/interfaces.rs:233`, the test at 268-285. The comment there: "A superclass path is followed on the first argument alone … with determined parameters it would also have to carry them, which nothing needs yet (SW-6037)" |
| `interface VectorSpace (k d: Type) [auto field: Field k]` | `E-INTERFACE-SHAPE`: "an interface's parameters are types" **[reported; read]** | `check_interface_header`, `interfaces.rs:197`: every parameter must have type `Type`. The parser already accepts the bracket: `interface` and `type` share the parameter loop (`crates/syntax/src/parser.rs:1941-1969`) |
| Neither: the laws alone | "no `Mul` instance for `k`" **[reported]** | Inside the interface's body the only dictionaries are its earlier fields; with no `Field k` among them nothing gives `k` a `*` |
| The order `(k d)` | Instances would be found by `k`, the scalars | `interface_goal` (`interfaces.rs:889`) and `register_instance` (`:440`) read `args[0]`; the later arguments are unified after the instance is found (`unify_determined`, `:909`) |
| `instance …: VectorSpace k k` (either order) | `E-INSTANCE-HEAD`: "an instance must be for a type name applied to distinct variables" **[read; not reported, the session didn't get this far]** | `register_instance`, `interfaces.rs:524-527`: the first argument must evaluate to a data type |
| `instance … [auto sa: VectorSpace a k] [auto sb: VectorSpace b k]: VectorSpace (a, b) k` | `E-INSTANCE-PARAMETER`: "`k` isn't fixed by `VectorSpace (a, b) k`" **[read]** | `interfaces.rs:537-585`: a parameter is a head variable or an `auto` prerequisite on one, nothing else. SW-6037 stage 1 left this refused and filed SW-6054 |

What already works and is reused **[read]**:

- Later parameters that the first determines (`ToList (c: Type) (item: Type)`,
  `crates/elab/src/std/core/ToList.sw:16`): goals carry all arguments, a dictionary in scope
  carries its later arguments (`Candidate.rest`, `interfaces.rs:115`), and a mismatch is
  reported (`unify_determined`).
- A `type` with an `auto` parameter: `type LinearEquation (v d: Type) [auto ordV: Ord v]`
  (`aoc/src/Aoc/Common/Linear.sw:31`), `Map k v [ord := o]`. The dictionary is an ordinary
  parameter of the data type; the kernel sees nothing special (interfaces.md §11).
- Parents of a one-parameter interface, three levels deep: `Field` → `CommutativeRing` → `Neg`
  → `Sub` → `Add` (`std/Ring/Field.sw:17`, `std/Ring/CommutativeRing.sw:16`,
  `std/core/AddMul.sw:10-45`). In a function with `[auto field: Field k]`, `p * q` finds
  `field.ring.mul` and `p + q` finds `field.ring.neg.sub.add` by walking the parent fields
  (`locals`, `interfaces.rs:1446-1497`).

## 2. What the design has to get right

Three facts decide between the options.

**(i) Two spaces over one field must share that field.** The pair instance scales each half:
`scale p (x, y) = (scale p x, scale p y)`. Its law `scale (p * q) (x, y) = scale p (scale q (x,
y))` is proved from the two halves' own laws. That works only if `*` on `k` is the *same*
multiplication in the pair's law and in each half's law. Any design in which each space carries
its own private `Field k` breaks this (§3, option A).

**(ii) Finding an instance should stay a lookup.** Today it is: the interface and the type name
of the first argument are a key in a map (`self.tables.instances.get(&(interface, head))`,
`interfaces.rs:1098`); overlap is a duplicate-key check, the orphan rule is local, search ends
because each prerequisite is about a smaller type (interfaces.md §5.2, §5.6). The cache's
instance fingerprint is that map (interfaces.md §9.3). A design should keep the key.

**(iii) Which parameter is the key.** For prime fields the question hardly arises in
mathematics: a set of vectors with a given `+` can be a vector space over `Rat` in at most one
way, and over `Mod p` in at most one way, and never over both unless it has only the zero
vector (scaling by `p` would have to be both "multiply by zero" and invertible). So "one scalar
field per vector type" loses nothing for `Rat` and `Mod p`. What it does rule out is a type
that is a space over two fields where one contains the other: complex numbers over the reals
and over themselves, `GF(pⁿ)` over `GF(p)` and over itself. std has neither today.

## 3. The options

### A. Parents on any parameter (`field: Field k` as a field)

The requested shape. Lift the one-parameter restriction and let a parent field be an interface
applied to any parameter; parent paths carry the right argument.

- **Reads best at a use:** `[auto space: VectorSpace d k]` and nothing else; the field and the
  group come out of `space`.
- **Fails fact (i).** Write the pair instance: `[auto sa: VectorSpace a k] [auto sb:
  VectorSpace b k]`. There are now two `Field k` dictionaries in scope, `sa.field` and
  `sb.field`, and nothing says they are equal. Any `p * q` is `E-INSTANCE-AMBIGUOUS` (that is
  §5.8 (c)'s rule, working as designed). Picking one by name doesn't help: with `field =
  sa.field`, the pair's `scaleMul` needs `sb.scale (sa.field.mul p q) y = sb.scale p (sb.scale
  q y)`, and `sb`'s law is about `sb.field.mul`. It is **unprovable** inside the instance. At
  concrete types the two fields are the same by computation (§5.8 (b)), but the generic
  instance is checked with abstract ones. **[inferred, from §5.8 and the law's statement]**
- The same hits any theorem about two spaces (a linear map between them) and
  `Aoc.Common.Linear` if it ever mixes two vector types over one `k`.
- This is the reason mathlib's `Module` takes the ring as an instance argument rather than
  extending it (see §4).

**Rejected** for parents on a *later* parameter. For the *first* parameter the problem doesn't
arise the same way (two dictionaries about the same `d` in one scope are already an ambiguity
today, and already rare), so that half is kept: rule 1 of the recommendation.

### B. `auto` parameters on the interface (recommended, with A's first-parameter half)

`interface VectorSpace (d k: Type) [auto field: Field k] = { neg: Neg d, scale: …, laws }`.

- The record's type is `VectorSpace d k [field := f]`: which field it is over is part of the
  type, as which ordering a `Map` uses is part of `Map k v [ord := o]`. Two spaces written in
  one signature after one `[auto field: Field k]` have the same `f` by construction, so fact
  (i) holds and the pair instance's laws go through.
- A generic use asks for both: `[auto field: Field k] [auto space: VectorSpace d k]`. One more
  bracket than A. Leaving `field` out is an error at the signature, "no `Field` instance for
  `k`", which is the right place.
- Instance search is unchanged in kind: the dictionary argument is one more *determined*
  argument. A goal `VectorSpace Place ?k [field := ?f]` finds the instance for `Place`, which
  gives `k := Rat` and `f := Rat.instField`.
- **Parents or `auto` parameters for the group on `d`?** Both work. A parent (`neg: Neg d`) is
  what `CommutativeRing` and today's `Aoc.Common.VectorSpace` do, keeps a use at two brackets
  instead of three, and keeps one habit ("an interface contains what its key type needs"). The
  cost is one rare ambiguity, at the bottom of this section. Call made: parent.

### C. The scalar type inside the dictionary

`interface VectorSpace (d: Type) = { Scalar: Type, field: Field Scalar, neg: Neg d, scale:
Scalar → d → d, … }`: one parameter, no search change. This is Rust's and Haskell's shape (§4).

- It lives in `Type 1` (a field of type `Type`), which the header check refuses and
  type-former-interfaces.md's stage 0 probe found unworkable in generic code ("Item-field
  alternative fails generically", SW-6037's ticket).
- Generic code can't say "over `Rat`" or "the same scalars as that other space" without an
  equation between types, and `LinearEquation`'s `terms: Map v k` has nowhere to get `k` from.
  Rust and Haskell get away with it because `V::Scalar` / `Scalar v` is a type-level function
  the compiler normalises; Stitchwort has no such thing and shouldn't grow one for this.
- Fails fact (i) for the same reason as A, plus a type equation.

**Rejected.**

### D. No language change: a plain record, passed by name

`type VectorSpace (d k: Type) [auto field: Field k] [auto neg: Neg d] = { scale: …, laws }` is
accepted today **[inferred: it is the shape of `LinearEquation`; not probed]**. Laws, lemmas,
the pair construction and transport can all be written. What is lost: it is not an interface,
so nothing finds it. Every call in `Aoc.Common.Linear` and day 7 passes the space by hand, and
`space.scale` can't be a method found from the types. It is the fallback if Matt wants no
change to interfaces; the std file from stage 1 would be nearly the same text.

### E. Lean-style search: every parameter an input, any instance head

`VectorSpace k d` with both as inputs, `instance [Field k]: VectorSpace k k`, instances matched
by unification with priorities. It is the only option under which the requested `instField`
exists as written.

- Gives up fact (ii): `VectorSpace k k` overlaps every other instance (with `k := (a, b)` it
  overlaps the pair instance), so overlap can't be refused and must be ranked; mathlib gives
  its `Semiring.toModule` a raised priority for exactly this (§4). The overlap check stops
  being local, "which instance" can change when an unrelated one is added, and the search
  needs backtracking and a termination story.
- With `k` an input, `scale 2 place` no longer knows what `2` is; mathlib users write
  `(2 : ℝ) • v`.

**Rejected.** The uses in hand don't need it (§2 (iii)).

### Summary

| | Pair instance provable | Search stays a lookup | A use asks for | `scale 2 place` | New syntax | Kernel |
|---|---|---|---|---|---|---|
| A parents on any parameter | **no** | yes | 1 bracket | works | none | none |
| **B `auto` parameter for `k`'s field, parent for `d`'s group** | yes | yes | 2 brackets | works | none | none |
| C scalar type as a field | no | yes | 1 bracket + equations | n/a | none | none (`Type 1` record) |
| D plain record | yes | no search | passed by hand | by hand | none | none |
| E Lean-style | yes | **no** | 3 brackets in Lean | needs `(2: Rat)` | none | none |

**The ambiguity B keeps.** In a function with `[auto field: Field k] [auto space: VectorSpace
k k]` (an *abstract* space of `k` over itself), `x + y` on `k` has two routes, `field.ring.neg…`
and `space.neg…`, and is `E-INSTANCE-AMBIGUOUS`. It doesn't arise with `VectorSpace.ofField`
(its `neg` *is* `field.ring.neg` by computation, and candidates that compute equal are merged,
`interfaces.rs:1023-1045`) or at any concrete type. Making the group an `auto` parameter too
would remove it at the price of a third bracket on every use. Not worth it; the error is loud
and names both routes.

## 4. How other systems do it

- **Lean 4 / mathlib.** `class Module (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M]
  extends DistribMulAction R M` [M1]: the ring and the additive group are instance arguments of
  the class, not parents. That is option B in full (both structures as arguments). No
  `outParam`: `R` and `M` are both inputs, and `instance (priority := 1100) Semiring.toModule
  [Semiring R] : Module R R` [M1] is option E's variable-headed instance with a priority.
  Lean's `extends` (parents as fields with generated projections and instances) is option A's
  mechanism; mathlib chooses not to use it here.
- **Haskell.** The `vector-space` package: `class AdditiveGroup v => VectorSpace v where type
  Scalar v :: Type; (*^) :: Scalar v -> v -> v` [H1]. The vector type is the only class
  parameter and determines its scalars (an associated type, the modern form of a functional
  dependency `v -> s`), the group is a superclass on it, and nothing is required of the
  scalars. There is no instance for all fields: `Double`, `Float`, `Int`, `Integer`, `Ratio a`
  each have their own [H1]. The pair instance has to state the sharing as type equations:
  `(VectorSpace u, s ~ Scalar u, VectorSpace v, s ~ Scalar v) => VectorSpace (u, v)` [H1].
  Haskell has no laws to prove, so fact (i) never bites.
- **Rust.** `cgmath`: `pub trait VectorSpace: Copy + Clone where Self: Zero + Add<Self, Output
  = Self> + … + Mul<Self::Scalar, Output = Self> … { type Scalar: BaseNum; }` [R1]. Again one
  scalar type per vector type (an associated type), supertraits on the vector type, and a
  bound on the scalar. A trait with a generic parameter, `trait VectorSpace<K>`, would be the
  "both inputs" form; that Rust's coherence rules then allow one impl per `(Self, K)` pair is
  **unverified** here.
- **Rocq.** Type classes are records and parents can be given either way: as class parameters
  ("One can also parameterize typeclasses by other typeclasses, generating a hierarchy of
  typeclasses and superclasses") or as substructure fields marked `::` [C1]. The parameter
  form is option B; the manual says generalisation over them "is done automatically" with its
  backtick binders, so a use need not list them. Canonical structures (the other Rocq
  mechanism, keyed on a projection's head symbol much as Stitchwort keys on a type name) were
  not looked at: **unverified**.

**Reading.** The two libraries that fix one scalar type per vector type (Haskell, Rust) are
the two that find instances by the vector type alone, as Stitchwort does. The one library that
proves laws about pairs of modules (mathlib) passes the ring as an argument so that it is
shared. The recommendation takes both: key and determination from the first group, sharing
from the second.

## 5. The recommended design

### 5.1 Rules (user-visible)

**R1. Parents on a several-parameter interface are about its first parameter.** A field whose
type is an interface must be that interface applied to the first parameter (`neg: Neg d`), as
today for one parameter. A parent about a later parameter is refused, with the fix:

```
E-INTERFACE-SHAPE: the parent field `field` is about `k`, but instances of `VectorSpace` are found by `d`
note: ask for it as a parameter of the interface instead:
      `interface VectorSpace (d k: Type) [auto field: Field k] = { … }`
```

**R2. An interface may have `auto` parameters.** After its type parameters, `[auto name: I p]`
where `I` is an interface and `p` one of the type parameters. Then:

- the interface's type is written `VectorSpace d k`, and the dictionary is filled in from
  scope or by search wherever the type is written, exactly as `Map k v`'s ordering is; it can
  be given by name, `VectorSpace d k [field := f]`;
- each method takes it first: `VectorSpace.scale: [d k: Type] → [auto field: Field k] → [auto
  vectorSpace: VectorSpace d k] → k → d → d`;
- inside the interface's body it is a dictionary in scope, so the laws can write `Mul.mul p q`
  and `Add.add p q` on `k`;
- for search it is a determined argument: the instance found for `d` says which field.

**R3. An instance parameter may be fixed by a prerequisite** (SW-6054). Besides head variables
and prerequisites on them, an instance may have parameters that appear, as a bare variable, in
a later argument of a prerequisite's type. They are filled by the instance found for that
prerequisite, never searched for:

```
instance Pair.instVectorSpace [auto field: Field k] [auto spaceA: VectorSpace a k] [auto spaceB: VectorSpace b k]:
    VectorSpace (a, b) k := …
```

Here `a` and `b` are head variables, `spaceA` and `spaceB` prerequisites, and `k` and `field`
are fixed by `spaceA` (and must agree with `spaceB`, or `(Rat, Mod 7)` gets today's message:
"`Mod.instVectorSpace` gives `VectorSpace (Mod 7) (Mod 7)`, but `VectorSpace (Mod 7) Rat` is
needed"). A parameter that is neither kind keeps `E-INSTANCE-PARAMETER`.

**R4. A global instance's dictionary arguments are the ones search finds.** If an instance's
result type gives an `auto` argument by name, it must compute to what resolution finds for it
in the instance's own context, the same check as §5.8 (b) for parents (`E-INSTANCE-SUPER`).
So at concrete types every route to `Field Rat` is `Rat.instField`.

**Unchanged:** an instance is for a type name in the first argument; one instance per interface
and type name; the orphan rule; `E-INSTANCE-REDUNDANT` (`[auto neg: Neg d] [auto space:
VectorSpace d k]` is still redundant; `[auto field: Field k] [auto space: …]` is required, not
redundant, as `field` is not a parent); named alternatives passed by name.

### 5.2 Order and determination

`VectorSpace (d k: Type)`: the vector type first, read "`Place` is a vector space over `Rat`",
as `ToList (Set k) k` reads "a set of `k` lists as `k`s". The first parameter is the key and
determines the rest. That is the rule interfaces already have (D3960), so nothing new is
learned, and:

- `VectorSpace.scale 2 place` knows `2` is a `Rat`; `scale Add.zero x` in a lemma needs no
  annotation.
- One scalar field per vector type. For `Rat` and `Mod p` nothing is lost (§2 (iii)). A second
  field for the same type (complex over real) is a named alternative passed by name, as a
  second ordering of `Nat` is, or a wrapper type.
- The other order with a marker ("found by the second") was considered and dropped: a second
  rule for one interface. Keeping `k` an *input* while keying on `d` (a key of two type names)
  is compatible with this design later, if a real use for two fields over one type turns up:
  programs that let `d` determine `k` would keep working for every type with one instance.

### 5.3 "Every field is a space over itself"

Not a global instance (it would be for every type at once: option E). In std:

```
--| A field as a vector space over itself: scaling is multiplying.
def VectorSpace.ofField [auto field: Field k]: VectorSpace k k := { neg = field.ring.neg, scale = Mul.mul, … }

instance Rat.instVectorSpace: VectorSpace Rat Rat := VectorSpace.ofField
```

One line per field type, next to its `Field` instance. The check that `Rat.instVectorSpace.neg`
is `Rat.instNeg` passes by computation (`Rat.instField.ring.neg`). In generic code over `[auto
field: Field k]`, `k` as a space over itself is `VectorSpace.ofField`, bound with a `let` or
passed by name.

`Mod p`: std has `CommutativeRing (Mod n)` (`std/Mod/Mod.sw:524`) but no `Field (Mod p)`, since
that needs a proof that `p` is prime and an instance can't take one (`E-INSTANCE-PARAMETER`).
It would be a named alternative, `Mod.field (prime: …): Field (Mod p)`, and
`VectorSpace.ofField [field := Mod.field prime]` its space. Because the field is in the type
(R2), generic code called with it can't silently mix it with another field. Whether instances
should be able to ask for a proof is a separate question, not needed here.

### 5.4 What changes in the compiler

All in `crates/elab/src/interfaces.rs` unless said. **[read]** for what is there, **[inferred]**
for what the change needs.

| Rule | Change |
|---|---|
| R1 | `check_interface_field` (`:233`): drop the `own_params > 1` refusal; keep "applied to the parameter" as "applied to the first parameter" (it already tests variable 0); new message for a later one. `after_interface`, `super_paths`, `check_supers` (`:670`), `check_redundant` (`:776`) and `locals` (`:1446`) follow a parent on `args[0]` alone, which is right for one-parameter parents. A parent that itself has later parameters (`toList: ToList d item`) needs `locals` to fill `rest` by evaluating the field's type at the child's arguments (`:1489` sets it empty); do that, it is a few lines |
| R2 | `check_interface_header` (`:197`): type parameters first, then `auto` parameters whose type is an interface of a type parameter (the test `examples/reject/data-auto-not-interface.sw` shows the data-type version exists). `after_interface` (`:334-396`) builds each method by re-binding the first `n_params` binders as implicit: bind the `auto` ones as `auto`. Goals: `determined` (`:900`) already takes every argument after the first, so the dictionary is unified like `item` is. The record-literal filling of a parent (§5.8 (a)) is untouched |
| R3 | `register_instance` (`:537-585`): a third `InstanceParam` kind, `Determined`; accept a non-head parameter that occurs bare in a later argument of a prerequisite's type; relax `E-INSTANCE-CONTEXT`'s test to the prerequisite's *first* argument only. `attempt`'s commit loop (`:1156-1191`): a `Determined` parameter is a fresh unknown with no obligation; the prerequisites' own `unify_determined` solves it. `cache/rows.rs:151-175` encodes the new kind (a cache format bump) |
| R4 | `validate_instance` (`:655`): for each `auto` argument in the result type, resolve its goal in the instance's context and compare, reusing `check_supers`' body |

Not read, so risks for the stage lanes: how `auto.rs` orders the two obligations a method call
creates (`Field ?k` and `VectorSpace ?d ?k [field := ?f]`); if `Field k` is solved first from
scope and the space found says another field, the result is `unify_determined`'s mismatch,
which is correct but should name the two fields. And whether dot-notation on a dictionary
(`space.scale`) and the printer's `method_of` (`:162`) cope with the extra argument.

### 5.5 Search: ends, agrees, and says so when it can't

- **Ends.** The only searches an instance starts are for prerequisites on head variables, each
  about a strictly smaller type, as today (interfaces.md §5.2). Parameters under R3 are filled
  by unification, not searched, which is why R3 doesn't allow a *prerequisite on* a determined
  variable that isn't itself fixed by another prerequisite: that form can loop (an instance
  for `J (List x)` asking `I x m` then `J m`, with `I Nat (List Nat)`), and Haskell needs
  `UndecidableInstances` for it (**unverified**). The step budget (`BUDGET`, `:45`,
  `E-INSTANCE-BUDGET`: "this is a limit, not a missing instance") stays the backstop: a limit
  fails, it never picks (D2543).
- **Agrees (coherence).** The key is still `(interface, type name of the first argument)`, so
  overlap and orphan checks are the same duplicate-key and ownership checks. Determined
  arguments are a function of the first, by induction over the instance found. R4 makes the
  dictionary arguments canonical. For dictionaries in scope nothing is promised, as today:
  two different ones are `E-INSTANCE-AMBIGUOUS`, never a silent choice.
- **Errors a user will meet.**

| Situation | Message |
|---|---|
| `[auto space: VectorSpace d k]` with no field in scope | `E-INSTANCE-NONE`: "no `Field` instance for `k`", at the signature. Add a note when it arises from an interface's `auto` parameter: "`VectorSpace d k` needs a `Field k`: add `[auto field: Field k]` before it" |
| `VectorSpace Rat Place` (order swapped) | the instance for `Rat` is found, then the mismatch "`Rat.instVectorSpace` gives `VectorSpace Rat Rat`, but `VectorSpace Rat Place` is needed", with the existing note that the first parameter decides the others. Good enough |
| A space over a different field than the one in scope | the mismatch above, showing `[field := …]` on both sides (only then: the printer should hide a dictionary argument that is the canonical one) |
| Parent about a later parameter | R1's message |
| `instance …: VectorSpace k k` | `E-INSTANCE-HEAD` as today, plus a note when the body's type is otherwise fine: "write it as a `def` and give each type its own instance from it" |

### 5.6 Kernel, erasure, cache, formatters

- **Kernel and trust.** Nothing changes and nothing is trusted. The kernel sees a record type
  with one more parameter (as `Map`'s ordering is), definitions, and applications
  (interfaces.md §11). `docs/core.md` needs no edit. A wrong instance choice by the elaborator
  could at worst produce a term that fails to check, or a well-typed program that uses a
  different dictionary than intended; the second is what R4 and the ambiguity errors exist to
  prevent, and no proof can be made unsound by it.
- **Run time.** A method takes one more dictionary argument (`field`), which `scale` itself
  never reads. At a known instance the method projects to the type's own function as today
  (interfaces.md §5.13). **[inferred]**
- **Hashes.** No existing declaration's term changes: methods of existing interfaces are built
  as before. Stage lanes should show `hash_stability` unmoved, as SW-6037 stage 1 did.
- **Check cache** (interface-digest-cache.md). The digest is "default-include" (rule 1): the
  interface table and the instance table are written to the entry and so to the digest
  **[read: `cache/rows.rs:151` encodes `InstanceInfo`]**. R3 adds an `InstanceParam` kind, so
  the entry format version bumps once. The instance fingerprint's key is unchanged.
- **Formatters.** No syntax changes. `interface N (…) [auto x: T] = { … }` already parses in
  the Rust parser (the shared loop, `parser.rs:1941-1969`) and the self-hosted one shares its
  `type`/`interface` parameter groups (`tools/fmt/src/Syntax/DeclParser.sw:1052-1089`,
  `params: List Group`) **[read, not run]**. So neither formatter changes and no construct
  moves into or out of a slice. Stage 1 confirms by formatting the new std file with both.
- **Docs.** `docs/guide/05-interfaces.md` and `docs/syntax.md` gain R1 to R3 with the
  `VectorSpace` example; not a feature-tour page (not a highlight on its own).

## 6. Products and transport (use 2)

**Pairs.** std has `DecEq`, `Ord`, `Show` and `Finite` for pairs (`std/core/*.sw`) but no `Add
(a, b)`. Stage 3 adds `Pair.instAdd`, `instSub`, `instNeg` (componentwise, laws by the halves'
laws) and then `Pair.instVectorSpace` as in R3. `(Rat, Rat)` is then a vector space over `Rat`
with no further text.

**Transport.** Day 7's `Place = { x: Rat, y: Rat }` hand-writes five operations, five lemmas
and four instances with `algebra` twice per law (`aoc/src/Aoc/Year2026/Day07/Day07.sw:52-95`).
What it needs is "`Place` is `(Rat, Rat)` renamed, so everything true of the pair is true of
it". std has no type for that (no `Iso` or `Equiv` found by grep). Stage 4 adds, as plain
library code with no language change:

```
--| Two types with the same values: a way across and back that loses nothing.
type Iso (a b: Type) = { to: a → b, from: b → a, fromTo: ∀ (x: a) => from (to x) = x, toFrom: ∀ (y: b) => to (from y) = y }

def Add.transport (iso: Iso a b) [auto add: Add b]: Add a := { zero = iso.from Add.zero, add = x y => iso.from (iso.to x + iso.to y), … }
def Sub.transport …   def Neg.transport …
def VectorSpace.transport (iso: Iso d e) [auto field: Field k] [auto space: VectorSpace e k]: VectorSpace d k := { neg = Neg.transport iso, … }
```

and `Place` becomes its iso (two functions, two one-line proofs) and four one-line instances
(`instance Place.instAdd: Add Place := Add.transport Place.iso`, …). The parent checks pass by
computation because each `transport` builds its parent with the parent's `transport`. An
instance whose body is a call is already allowed (interfaces.md §5.2).

Costs: `place + other` now goes to the pair and back at run time (two small allocations); and
`Place.plus` is no longer a function with its own equations, so proofs about `Place` unfold
through the iso. If either hurts, the alternative is a `derive` that generates the
componentwise instances for a record whose fields all have them, as `DecEq` is derived today;
that is a compiler feature with generated proofs and should wait for evidence that transport
isn't enough. Call made: library `Iso` first.

## 7. `Aoc.Common.Linear` over any field (use 3)

Today **[read]**: `Aoc.Common.VectorSpace (d: Type)` with `scale: Rat → d → d` and a `Neg`
parent (`aoc/src/Aoc/Common/Linear.sw:12-19`); `LinearEquation (v d: Type)` with `terms: Map v
Rat`; `Linear.Pivot` with `nonzero: coefficient ≠ Rat.zero`; elimination dividing by
`pivot.coefficient.inv`. `Proofs/Linear.sw` is 40 theorems, and names `Rat.` 15 times in all,
every one `Rat.zero`: the proofs already go through the interface's laws and ring facts, not
`Rat`'s own lemmas.

After: `LinearEquation (v d k: Type) [auto ordV: Ord v]` with `terms: Map v k` (the type needs
`k` as a parameter: there is no way to compute it from `d` in a type, see option C);
definitions take `[auto field: Field k] [auto space: VectorSpace d k]`; `Rat.zero` becomes
`Add.zero`, `0`/`1` literals `Add.zero`/`Mul.one`, `.inv` becomes `Field.inv`, `!= 0` goes
through `Field`'s `DecEq`, `Rat.mul`/`Rat.add` become `*`/`+`. The AoC `VectorSpace` and
`VectorSpace.instRat` are deleted for std's. `Constraints.sw`, `Proofs/PropagatorLaws.sw` and
day 7 follow. No D question: it is the refactor the request asked for.

## 8. Questions for Matt

**D4008: Let interfaces take `auto` parameters, and parents on the first of several
parameters, so std can state `VectorSpace`?** [rec: yes]
- *The problem.* A vector space's laws talk about two types, and need `k` to be a field and
  `d` to have `+`. A two-parameter interface can't say either today, so std can't hold a
  vector space with laws.
- *The change.* `interface VectorSpace (d k: Type) [auto field: Field k] = { neg: Neg d, … }`:
  the same bracket a `type` already takes, plus parent fields about the first parameter, plus
  instances like "a pair of spaces over `k` is a space over `k`" (SW-6054). No new syntax, no
  kernel change. The field is a bracket rather than a parent field (the shape first asked for)
  because with a parent, two spaces over the same `k` each carry their own field and the pair
  instance's laws can't be proved; mathlib made the same choice.
- *What it should do.* std `VectorSpace` with its laws, lemmas proved once for every space,
  pairs, and `Aoc.Common.Linear` over any field. Generic code asks `[auto field: Field k]
  [auto space: VectorSpace d k]`. About 3 hours of lanes (estimated).
- *If no:* option D, a plain record passed by hand: std still gets the laws and lemmas, but
  nothing finds a space from the types.

**D4009: The vector type comes first and fixes its scalar field: `VectorSpace Place Rat`, one
field per vector type?** [rec: yes]
- *The problem.* Instances are found by the first parameter. Either the vectors or the scalars
  must be it, and either the scalars are then looked up (determined) or must always be given.
- *The change.* `VectorSpace (d k: Type)`, vectors first, the instance for `d` says what `k`
  is: today's rule for `ToList`, unchanged.
- *What it should do.* `scale 2 place` knows `2` is a `Rat`. Nothing is lost for `Rat` and
  `Mod p` (a type can't be a space over both, and over each in only one way). A type that is a
  space over two nested fields (complex over real and over itself) gets one instance and one
  named alternative. Lean keeps both as inputs and pays with `(2 : ℝ) • v`; Haskell's and
  Rust's libraries fix the scalar per vector type as proposed here.

**D4010: "Every field is a vector space over itself" as a std function plus a one-line
instance per field type, not one instance for all types?** [rec: yes]
- *The problem.* The request had `instance VectorSpace.instField [auto field: Field k]:
  VectorSpace k k`. An instance for a bare type variable is refused (an instance is for a type
  name, D158), because it overlaps every other instance and finding one would stop being a
  lookup.
- *The change.* `def VectorSpace.ofField [auto field: Field k]: VectorSpace k k`, and `instance
  Rat.instVectorSpace: VectorSpace Rat Rat := VectorSpace.ofField`; each later field type adds
  that one line.
- *What it should do.* The same programs check at `Rat`. Generic code over an abstract field
  that wants `k` as a space over itself names `VectorSpace.ofField`. Allowing variable-headed
  instances with priorities (Lean's way) is the alternative; it is a different, larger design.

Calls I made (reversible; say if any should be yours):

- The group on `d` is a parent (`neg: Neg d`), not a second `auto` parameter; the rare
  ambiguity it leaves is described at the end of §3.
- Parents about a later parameter are refused outright rather than allowed with a warning.
- R3 requires the determined parameter to appear bare in a prerequisite's later argument, and
  doesn't allow searched prerequisites on determined variables (termination, §5.5).
- R4 reuses `E-INSTANCE-SUPER`; a mismatch of a determined dictionary stays `E-TYPE-MISMATCH`
  (SW-6037's call) with the field shown.
- Transport is a library `Iso` with `transport` functions; a `derive` waits for evidence.
- Names: `VectorSpace.ofField`, `Rat.instVectorSpace`, `Pair.instVectorSpace`, `Iso`,
  `X.transport`; the lemma names `scaleZeroLeft`/`scaleZeroRight` are the AoC session's.
- `LinearEquation` gains `k` as a third type parameter.
- No feature-tour page.

## 9. Tickets to file

Agent-time estimates from similar lanes' actuals: SW-6037 stage 1 (the last change to this
code, Opus) took 19 min against 60 estimated, its std stage 22 min; SW-6258 (`Field`, Opus) 6
min against 30. All wait for D4008 to D4010. Lane tests are by name, one at a time; no suites.

| # | What | Model | Est. | Targeted tests | After |
|---|---|---|---|---|---|
| 1 | **R1 + R2 in the elaborator, and std `VectorSpace`.** `check_interface_field`, `check_interface_header`, methods with `auto` binders, the messages in §5.5. New file `std/Ring/VectorSpace.sw`: the interface, `VectorSpace.ofField`, `Rat.instVectorSpace`, `scaleZeroLeft`, `scaleZeroRight`, `negScale` (`scale (-1) x = -x`), one `test`. Accept example (the interface, a generic function with both brackets, a named alternative given `[field := …]`); reject examples (parent on a later parameter; `auto` parameter that isn't an interface; no field in scope). Guide page 05 and `docs/syntax.md`. Format the std file with both formatters and report any difference. **Absorbs SW-6261** | Opus (core language, D2506) | 45 min | the new accept and reject examples by name; `examples/reject/interface-shape.sw` and `data-auto-not-interface.sw`; the `ToList` examples SW-6037 added; `check --std --std-dir crates/elab/src/std` on `Ring/VectorSpace.sw` and `Ring/Field.sw`; `hash_stability` prelude snapshot unchanged | D4008-10 |
| 2 | **R3 + R4: instance parameters a prerequisite fixes** (SW-6054), the canonical check on dictionary arguments, the cache row and format bump. Accept: a two-parameter interface with a pair instance whose later argument comes from the halves; reject: a parameter nothing fixes, halves that disagree, a result type naming a non-canonical dictionary. **Replaces SW-6054** | Opus | 40 min | the new examples by name; `instance-context.sw`, `instance-diamond.sw`, `instance-ambiguous.sw` rejects; the `ToList` examples; `hash_stability` prelude | 1 |
| 3 | **std pairs.** `Pair.instAdd`, `instSub`, `instNeg`, `Pair.instVectorSpace`, with tests at `(Rat, Rat)` | Sonnet | 25 min | `check --std` on the edited files; their `test`s | 2 |
| 4 | **std `Iso` and transport.** `Iso` (with `refl`, `flipped`, `then`), `Add.transport`, `Sub.transport`, `Neg.transport`, `VectorSpace.transport`; day 7's `Place` rewritten through `Place.iso` and std's `VectorSpace` (its own `Place.plus` etc. removed if nothing else uses them) | Sonnet | 40 min | `check --std` on the new file; check of `Aoc.Year2026.Day07` only | 1 (and 3 for `(Rat, Rat)`) |
| 5 | **`Aoc.Common.Linear` over `Field k`** (§7): `Linear.sw`, `Proofs/Linear.sw`, then `Constraints.sw`, `Proofs/PropagatorLaws.sw`; delete the AoC `VectorSpace`. Stop and report if a proof needs a `Rat` fact that `Field` lacks (file it as a std lemma) | Sonnet | 60 min | check of the `Aoc.Common` namespaces edited and `Aoc.Year2026.Day07`, nothing wider (the whole-AoC check is Overmind's) | 1; after 4 if both touch day 7 |

Order: 1, then 2 and 5 can run together (different files), then 3, then 4. Stage 1 alone meets
"std `VectorSpace` + a field over itself + `scaleZeroLeft`/`Right`".

## What was not verified

- Nothing was run. The three refusals in §1's first rows are as the AoC session reported them;
  the last two rows are read from the code, not tried.
- Option D (a plain record with `auto` parameters checks today) is inferred from
  `LinearEquation`'s shape.
- §5.4: `auto.rs`'s ordering of the two obligations, dot notation on a dictionary with an
  `auto` parameter, the printer, and how record-literal parent filling (§5.8 (a)) behaves when
  the record type has a dictionary parameter were not read.
- That `Iso`'s `fromTo` for a record against a pair is a one-line proof (it depends on whether
  the kernel's conversion has eta for records; not checked).
- The self-hosted formatter's handling of `[auto …]` on `interface` is read from the parser's
  source, not run; whether its slices' proofs cover that parameter form was not checked. If it
  refuses the new std file, that is a finding for Matt (D3688), not something stage 1 changes.
- §7's "the proofs go through the laws" is from counting `Rat.` in `Proofs/Linear.sw`; the
  file was not read proof by proof, and `Constraints.sw` and `PropagatorLaws.sw` were only
  grepped.
- Other languages: the lines marked **unverified** in §4 and §5.5; Rocq's canonical structures
  not looked at.

## 10. Sources

Fetched 8 December 2026.

- [M1] mathlib4, `Mathlib/Algebra/Module/Defs.lean` (`class Module`, `Semiring.toModule`): https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Module/Defs.lean
- [H1] Hackage, `vector-space`, `Data.VectorSpace`: https://hackage.haskell.org/package/vector-space/docs/Data-VectorSpace.html
- [R1] docs.rs, `cgmath::VectorSpace`: https://docs.rs/cgmath/latest/cgmath/trait.VectorSpace.html
- [C1] Rocq reference manual 9.0, "Typeclasses": https://rocq-prover.org/doc/V9.0.0/refman/addendum/type-classes.html
