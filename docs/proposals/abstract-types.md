# Abstract types: hiding a library type's representation (SW-1065)

**Status:** 2 December 2026: D3867 yes, D3869 Bag only as a pilot; D3868 open, with a
new recommendation in §6a (compute on values, not on variables), which replaces option
B's "bodies compute" wherever the two differ. A paper lane: nothing in
the tree changed. Follows D2171 (undecided) and D2893 (`private-helpers.md` §5:
construction privacy is its own enforced feature, sharing only the owning-namespace
boundary with `@[internal]`).

How claims are marked: **[checked]** read in the code or docs at the place given;
**[measured]** run or counted today (the main checkout's release CLI on scratch files;
`grep` over `aoc`, `games`, `tools`, `examples` and std); **[cited]** from a page fetched
today, listed in Sources; **[inferred]** reasoning, not run; **[estimated]** a number I
expect.

## 1. In plain words

**The problem.** A library type's insides are open to every caller. `Bag k` is a record
of a `Map` of counts and a proof that each count is at least 1. Bag had no way to list
its entries, so 2026 day 1 wrote `ids.toBag.counts |> .toList` and its proof walks the
map with `Map.memToList` and `Map.keysDistinct`
(`aoc/src/Aoc/Year2026/Day01/Day01.sw:29`, `Proofs/Ranking.sw:93-108`) [checked].
Nothing flagged it: the gap in Bag's API (SW-5520) was found by a person reading the
day. Nine AoC files now depend on Bag being a map; if std changes how a bag is stored,
they break, and their theorems are stated about the map rather than the bag.

**The change.** `abstract type Bag … = { … }`. Outside the type's home (the namespace
that declares it, and those beneath), code and proofs can't build one by hand, read a
field, match on it or update a field: an error, `E-ABSTRACT`, which lists the type's
functions and says a missing one belongs in the library. Everything still computes:
`[1, 3].toBag.count 3 = 1` is still `byComputing`, tests and `run` are untouched, and
the kernel sees the same terms as today.

**What it should do.** A missing function or lemma becomes an error at the first caller
who needs it, instead of a quiet reach inside. Callers' code and theorem statements
mention only the API, so std can change a representation by re-proving its own lemmas.
Size of the clean-up, counted today: at least 28 lines in 9 files for Bag, 14 in 7 for Set, none
in applications for Map (§2.3) [measured].

**What it does not do**, and no design here can: make an invariant true. That takes a
proof field, which Stitchwort already has (§2.2).

## 2. What exists today

### 2.1 Nothing is hidden [measured]

On a scratch file, all of these check today: `def inside (bag: Bag Nat): Map Nat Nat :=
bag.counts`; a function matching `| { counts, .. } => counts.size`; and `def handSet:
Set Nat := { items = Map.empty }`. So do `theorem countThree: [1, 3].toBag.count 3 = 1
:= byComputing` and a test of the same, which must keep working.

What Stitchwort has near this:

| Feature | What it hides | From whom | Enforced by |
| --- | --- | --- | --- |
| `opaque def` (`docs/syntax.md` "Opaque definitions") | a definition's body, from conversion; "opaque *to the checker*, not private" | every declaration without `unfolding f` | elaborator and kernel; hashed [checked] |
| A theorem's proof (sealed theorems) | the proof term | everyone; users are hashed by its statement | kernel (`docs/core.md`, "Tests and content hashes") [checked] |
| Proof-local definitions (D3736, `E-PROOF-PRIVATE`) | names a proof defines | everything outside that proof | elaborator (`scope.rs:1109`) [checked] |
| `%` names | compiler-made names | all source | the lexer |
| `@[internal]` (D2890, SW-2037) | listings only; never an error | completion, `doc`, `search` | not built yet: no entry in `attributes.rs` [checked] |

None hides a type's constructor or fields.

### 2.2 Invariants are already carried by proof fields

`Bag` holds `positive: Bag.Positive counts` (`std/Bag/Bag.sw:27-30`); `Map` is a record
around a quotient of `Map.Raw`, which carries `ordered` and `sized`
(`std/Map/Map.sw:23`); `Char` is `MkChar code valid` (`docs/core.md`, "Text")
[checked]. A caller *can* write `{ counts = …, positive = … }` today, but only with the
proof, so no bad `Bag` exists anywhere, in programs or in the logic. This is Isabelle's
`typedef` (a new type that is a subset of an old one, §3) built from a record.

2025 day 8's `Boxes` is the case D2171 named. It is `{ points, pairs }` with the rule
"`pairs` is `closestFirst points`" kept in a doc comment: "A `Boxes` written out by hand
with other pairs gets answers that mean nothing" (`Day08.sw:33-41`), and every theorem
is stated about `Boxes.of points`, not about any `boxes` [checked].

Hiding the constructor would not fix that, in this or any language with proofs: the
type would still contain the bad values, so `∀ boxes, boxes.pairs = closestFirst
boxes.points` would still be false and unprovable, and each theorem would still need
`Boxes.of` [inferred]. Haskell and Rust accept "no caller can build one" as an argument
made outside the language; a prover can't use it. The fix is one erased field, `sorted:
pairs = closestFirst points`. So D2171's wish ("invariants needn't be re-proved at every
use") is answered by proof fields, and hiding is for something else: keeping callers off
the representation.

### 2.3 Who reaches inside today [measured, by grep]

| Type | Reaching in, outside its own std folder | For what |
| --- | --- | --- |
| `Bag` (`.counts`, `.positive`) | at least 28 lines in 9 AoC files, five days (2018 day 4, 2021 day 5, 2024 day 11, 2025 day 8, 2026 day 1); the grep misses the piped `\|> .counts` | the entries as a map or list; "each count is positive" |
| `Set` (`.items`) | 14 lines in 7 AoC files, all in proofs or proof arguments; no hand-built `{ items = … }` anywhere | borrowing a `Map` lemma: `keysDistinct`, `memKeys`, `memKeysOfContains`, `sizeInsert` |
| `Map` (`.raw`, `Map.Raw`, `Map.Tree`, `Map.ofRaw`, `Map.indRaw`) | 39 lines in 5 `examples/` files (the quotient examples), 1 in `Bag.sw` (`Map.Tree.combine`, line 180), 0 in `aoc`, `games`, `tools` | the examples are about the representation |
| `Text` (`MkText`) | 16 lines in 8 app files, 27 in std outside `Text/` and `core/` | its list of characters, which is its meaning |

Each Bag and Set line is a missing function or lemma (`Set.toListDistinct`,
`Set.memToList`). SW-5520 (`Bag.entries`, finished today on its own branch, not in this
count) frees 2026 day 1 and 2025 day 8. Its lane reports that three days still need
`.counts`, each for the bag *as a map*: 2024 day 11 iterates a map of counts as its
state, 2021 day 5 filters by count with `Map.filter` and `Map.sizeFilter`, and 2018
day 4's `Scores` is generic over a `Map` [reported by the orchestrator, not re-run]. Goals show the insides too: `(bag.add 3).count
3 = bag.count 3 + 1 := byComputing` fails with "computing both sides gives `({ raw =
Quot.lift (rawMap => Quot.mk { tree = …, ordered = …, sized = … }) … bag.counts.raw
}.get 3).getOrElse 0`" [measured].

## 3. What other languages do [cited, fetched 2 December 2026]

Body opacity (Lean's `@[irreducible]` and `opaque`, Agda's `opaque`, Rocq's `Opaque`,
Dafny's `opaque`/`reveal`, F\*'s `irreducible`) is compared in
`opaque-definitions.md` §4, from pages fetched on 25 October; rows below lean on it
where marked †. "Kernel" asks whether a small trusted checker enforces the hiding, or
only the front end.

| Language | What can be hidden | Does the defining module see through? | How proofs outside get at facts | Kernel, or elaboration only? |
| --- | --- | --- | --- | --- |
| **Lean 4** [L1, L2] | In a `module`, "all names are private by default"; a structure's constructor (`private mk ::`: "code outside the defining module can't construct new instances"); single fields; and the *body* of a public definition, which "cannot be unfolded" elsewhere unless `@[expose]` | Yes. Others get in with `import all`, "only allowed if the imported module and the current module are from the same Lake package" by default | Public theorems; `@[expose]` to let a body unfold; `import all` | The pages don't say [unverified]. † `@[irreducible]` binds only the elaborator; the `opaque` declaration kind binds the kernel and can't be reopened |
| **Agda** [A1, A2] | `abstract`: function bodies ("do not reduce"), data constructors, record fields and constructor. `private`: the name only | `abstract`: yes, and "child modules can see into the representation choices of their parent modules"; parents can't see into children | `abstract`: outside they "are treated as postulates"; a client "can only reason about equality … with the provided lemma". `private`: the body still computes, so "private names might show up in goals and error messages" | One checker. `private` is scope only: "the type checker has full access to all definitions". † `opaque` is "handled entirely at the elaborator level" |
| **Rocq** [R1] | `Module N : SIG := M`: whatever `SIG` doesn't state. A definition `SIG` leaves out is "not a defined object"; one it gives without a body prints as `*** [ N.x : N.T ]`. `Module P <: SIG` checks without hiding | Inside `M`, before sealing [inferred] | Only through what the signature states, lemmas included [inferred] | In the module system; I didn't check whether that is kernel code [unverified]. † `Opaque f` is a hint; `Qed` is final |
| **Haskell** [H1] | Export `T` without `T(..)`: "names the type but not the constructors or field names"; importers "cannot construct values" and "must use push, pop, and empty" | Yes | No proofs | The type checker (no separate kernel) |
| **Rust** [Ru1] | "By default, everything is private", struct fields one by one; `pub(crate)`, `pub(in path)` widen it | Yes: a private item "may be accessed by the current module and its descendants" | No proofs | The compiler |
| **OCaml** [O1] | A signature gives a type without its definition ("an abstract type") and leaves functions out | Yes, inside the structure | No proofs; the manual's reason is that users "cannot violate data structure invariants that operations rely on" | The type checker |
| **Idris 2** [I1] | Per name. A type: `export` gives "the type constructor", `public export` adds "data constructors". A function: `export` gives "its top level type", `public export` "the entire definition" | Yes | Only `public export` bodies compute in importers' types; and "`public export` definitions cannot use `private` or `export` names" | One checker |
| **F\*** [F1, F2] | An interface file (`.fsti`): `val t : eqtype` reveals "no definition of `t`"; a `val f` with no body "makes `f` abstract to the rest of the interface and all client modules". `private`: "will not be bound outside of the current module". The `abstract` qualifier is "DEPRECATED" | Yes: the `.fst` holds the definitions | Lemma signatures in the interface, proved in the implementation (`UInt32`'s `vu_inv`, `uv_inv`) | The type checker and SMT solver (no small kernel) † |
| **Dafny** [D1] | Export sets: for a `provides` name "only the name is known, not the details"; a datatype is exported as a bare `type D`; `reveals` adds the body or constructors. With no export set: `export reveals *` | Yes | Provided lemmas, or revealed bodies. † `opaque` functions with `reveal f();` are the separate, body-level tool | The verifier (SMT) |
| **Isabelle/HOL** [Is1] | Nothing by access control. `typedef` makes a *new type* from a non-empty set of an old one, with `Rep`, `Abs` and three facts (`Rep x ∈ A`, `Abs (Rep x) = x`, `y ∈ A ⟹ Rep (Abs y) = y`) | Everyone sees `Rep` and `Abs` [inferred: the theory shows no hiding] | Through `Rep`/`Abs` and the lemmas derived from the three facts (`Rep_inject`, `Abs_induct`, …) | The logic itself: the facts are "axiomatized for each typedef" |
| **Stitchwort today** | Bodies (`opaque def`), proofs, proof-local names (§2.1) | n/a | `f.unfold`, `unfolding f`, lemmas | Kernel for bodies and proofs; elaborator for names |
| **Proposed** (§5) | A type's constructor, fields, patterns and updates: names, not bodies | Yes, with the namespaces beneath it; no way in from outside | Exported lemmas; bodies still compute | Elaborator only (§5.3) |

What to take from them [inferred]:

1. **One switch per type is the common design**: Haskell's `T` against `T(..)`, Idris's
   `export`, OCaml's and Dafny's abstract type, Agda's `abstract`. Per-field privacy
   (Rust, Lean) exists where a getter costs something to write.
2. **Names and bodies are separate axes.** Lean separates private names from
   `@[expose]`; Dafny separates `provides` from `opaque`; Agda has `private` and
   `abstract`. Stitchwort already has the body axis (`opaque def`), enforced by the
   kernel.
3. **Systems that hide bodies by default pay at every proof by computation.** Lean
   needs `@[expose]`, Idris `public export`, Dafny `reveals`, and each grew an escape
   hatch (`import all`, `reveal`).
4. **Name-hiding with visible bodies leaks into goals**, and Agda says so in its
   manual: "from the user's perspective, we do not have subject reduction … This is
   just an illusion".
5. **The boundary is the defining module and what is nested in it** in Rust and Agda,
   the two with nested modules like Stitchwort's dotted namespaces.
6. **Isabelle puts the invariant in the type** and hides nothing: §2.2's point.

## 4. Options and their end states

**A. Convention only.** Mark fields `@[internal]` when that exists, so completion and
`doc` skip them. *End state:* nothing is an error; SW-5520 happens again, found by
review or not at all.

**B. `abstract type`: names hidden, bodies compute (recommended).** §5. *End state:*
no source outside a type's home mentions its representation; computation, tests and
the kernel are as now; a goal reached by computing can still show the insides, with a
note saying what they are.

**C. Sealed types: B, and the type's functions don't unfold outside the home** (Agda's
`abstract`, Rocq's `: SIG`, Lean's module default). *End state:* outside proofs never
see the insides, a new representation can't break them, and checks get faster where
maps are compared. But `[1, 3].toBag.count 3 = 1 := byComputing` fails outside std
unless the theorem says `unfolding Bag.count, List.toBag, …`, and so does every worked
example in a proof: the brief's fixed point, and item 3 above. It is also not a
separate feature: B plus `opaque def` on chosen functions is C for those functions,
with `unfolding` as the existing, kernel-checked way back. So C can be reached later,
function by function, with measurements, and needs no decision now beyond "not by
default".

**D. Per-part privacy** (private fields one by one, a private constructor with public
fields). *End state:* more to learn, for one use: "anyone may read it, only I may build
it", which is an invariant, and belongs in a proof field (§2.2). A read-only view of a
hidden field is a one-line function (`def Bag.toMap`).

## 5. Recommendation: B

### 5.1 What is hidden, and from whom

`abstract` before `type`, on a record or a data type, as `opaque` goes before `def`.
Outside the type's **home**, each of these is `E-ABSTRACT`:

- building: a record literal or a constructor application of the type;
- reading: a field (`bag.counts`, `.counts`, a generated shared field);
- taking apart: a pattern of the type in a `match`, an equation, a `let` or a lambda;
  `cases` on a value of it; an update `{ bag | counts = … }`.

All together, never separately (option D). Left alone: the type's name and parameters;
passing values around; every public function and theorem; instances found by type
(`==`, `show`, `Ord`); and all computation. Tactics obey the rule too: `cases`, and any
tactic that would split a value on the user's behalf, refuse an abstract type outside
its home; `byComputing`, `decide` and `rewrite` only compute.

**The home** is the namespace the type is declared in and every namespace beneath it,
as in Rust and Agda. `Boxes`, declared under `namespace Aoc.Year2025.Day08`, is open to
that file's solvers and to `Aoc.Year2025.Day08.Proofs`, `.Spec` and `.Tests`, which is
where its owner's proofs and tests live today [checked]; a type that wants a tighter
home gets a namespace of its own. Std declares every type directly under `Std`, so
there the home is the type's own namespace: `Std.Bag`, which is every declaration named
`Bag.…`; programs can't add to it (`E-STD-NAMESPACE`). `Set`'s code then can't reach
inside `Map`, which it doesn't today [measured: only `Bag.sw:180` does].

A file is too small a boundary (a day's proofs are in other files and child
namespaces); a project is too large (`Aoc.Common`'s types would be open to every day,
and all of std to itself).

**No way in from outside.** Lean has `import all` and Dafny `reveals`; this design has
neither. In one repository the owner is an edit away, which is the wanted pressure: the
function or lemma goes into the library, for every caller. A hatch can be added later
without breaking anything; removing one breaks whoever used it. Putting code beneath
the home is possible in a project, and shows in its namespace.

### 5.2 Interactions

- **`byComputing`, tests, examples, `run`.** Unchanged: the checker and the evaluators
  see the same terms as today.
- **`match` and `cases`.** Refused outside the home. A function over an abstract type
  binds it as a variable; a proof about every value uses the library's induction or
  normal-form lemma (§5.4).
- **Derived instances.** `DecEq` and `Show` are derived on demand today
  (`docs/syntax.md:547`, `:561`). An abstract type gets none: its owner declares them,
  as `Map.instShow` and `Bag.instShow` already do, printing `Map.fromList …` and
  `Bag.fromList …` rather than fields no caller could paste back
  (`Map.sw:996`, `Bag.sw:155-163`) [checked].
- **Generated lemmas.** `f.unfold`, `f.eq1` and the update lemmas of a function in the
  home state its body, fields and all. They stay usable (they are computation written
  as an equation), and what they leave in a goal gets the note below.
- **Hashing and the check cache.** `abstract` doesn't change any kernel term, so it
  stays out of content hashes, as attributes the kernel never sees do (D598), and
  unlike `opaque`, which changes what the kernel accepts. It does change what the
  elaborator accepts in *other* namespaces, so it goes in the declaring namespace's
  interface digest, which their cache keys cover (`parallel-checking.md:950`)
  [inferred]. Changing a representation still re-checks every user, as now: hiding
  names is not separate compilation.
- **Goal display.** A goal is the term, and is printed as it is. When a goal or message
  shown outside the home mentions a hidden field or constructor, it carries one note:
  "`counts` is part of `Bag`'s hidden representation, reached by computing through
  `Bag.add`: use a lemma about `Bag.add` (`Bag.countAdd`, `Bag.countAddOther`)", the
  names taken from the lemma links std's doc comments already carry (`Bag.sw:87`). Such
  a goal doesn't paste back outside the home: a deliberate exception to "a printed goal
  reads back", the one Agda makes (§3, item 4). Where a function's unfolding is never
  useful to callers, its owner makes it `opaque def`.
- **Extraction to JS and native.** No change: erasure and representations are as now,
  native pins don't move, and an abstract type in an `export` signature crosses as its
  representation, as today. JavaScript on the far side is outside the guarantee.

### 5.3 The kernel: not enforced there, and sound

The elaborator refuses the three kinds of use where it resolves a constructor, field or
pattern, as it does for `E-PROOF-PRIVATE`. The kernel is unchanged, and
`docs/core.md` needs no new rule.

That is sound because hiding only makes the elaborator accept *fewer* programs; every
term that reaches the kernel is one it accepts today. No theorem relies on hiding
(§2.2: invariants are proof fields), so a bug in the check could let a caller reach
inside, never prove something false. `opaque def` needed the kernel because the
elaborator and kernel must agree on what is stuck; here conversion doesn't change, so
they can't disagree [inferred]. What the kernel can't then certify is "this declaration
doesn't depend on Bag's representation", and with bodies computing nobody promises
that. Option C's functions, if ever made opaque, use the kernel's existing rule.

### 5.4 What a library must export

A caller of an abstract type has only its functions and lemmas, so the set must be
complete. The checklist, for std's style notes:

1. **Builders and readers** enough to make and inspect every value (`empty`, `add`,
   `fromList`; `count`, `toList`).
2. **Each reader after each builder**: `countAdd`, `countAddOther`, `countTake`.
3. **Extensionality**: values that read the same are equal (`Bag.ext`,
   `Map.eqIffToListEq`, `Set.ext`).
4. **A way to prove something of every value**: an induction rule over the builders,
   or a normal form (every bag is `bag.toList.toBag`).
5. **The invariant in callers' terms**, where they need it (`0 < n` for each entry of
   `Bag.entries`).
6. **A conversion to each neighbouring type callers already have lemmas for**, with the
   lemma tying it to the readers: `Bag.toMap`, with `bag.toMap.get x = Some n ↔
   bag.count x = n ∧ 0 < n`. The three days left after SW-5520 (§2.3) all want this
   one function: once a bag is handed over as a `Map`, `Map.filter`, `Map.sizeFilter`
   and code generic over maps apply, and nothing about how Bag stores it is promised.
   A field read and this function look alike today; the difference is that the
   function is a promise std keeps when the representation changes.

Two checks can be mechanical, as std tests that start as reports (as
`private-helpers.md` §4.4):

- **Leak:** a declaration in the home whose signature mentions a hidden field or
  constructor, and isn't `@[internal]`, is one no caller can use or satisfy: Rust's
  `private_interfaces` idea. `Bag.countSome` and `Bag.positiveInsertWith` would be
  listed today. Needs SW-2037 (`@[internal]`).
- **Coverage:** every public function in the home appears in the statement of at least
  one public theorem.

Neither finds a missing *function*; the error at the first caller does, which is the
SW-5520 case.

### 5.5 Migration

- **Bag** (pilot): after SW-5520's `Bag.entries`, add `Bag.toMap` with its lemmas
  (§5.4, item 6); move the remaining days (2018 day 4, 2021 day 5, 2024 day 11) onto
  it; mark it abstract.
- **Set:** add the lemmas the 14 lines borrow from `Map`; mark it abstract.
- **Map:** mark it abstract. `Map.Raw` and `Map.Tree` stay ordinary types for
  `@[internal]` (they hold their own proofs); the five examples about the quotient move
  to `Map.Raw`'s API or keep their own copy; `Bag.sw:180` takes a `Map` lemma.
- **Text: not abstract.** Its list of characters is what a text *means*
  (`docs/core.md`, "Text"), as an array is its list; 43 lines use `MkText` on purpose.
- **AoC and the roguelike:** `Boxes` gets the proof field `sorted`, and its theorems
  are restated for any `boxes`; that needs no new feature and can start now. A survey
  finds the other types with a "built by" rule in a comment (two files say so in those
  words [measured]). `Aoc.Common`'s types become abstract one at a time, after std.

## 6. Cost and stages [estimated, agent time]

For scale: D3736's `E-PROOF-PRIVATE`, a similar name-resolution check, was decided at
19:46 and built by 20:27 (`docs/worklog/2026-11-24.md`) [checked].

| Stage | What | Model | Estimate |
| --- | --- | --- | --- |
| 0 | `Boxes` with a proof field (independent of the decisions) | Sonnet | 40 min |
| 1 | `abstract type`: parser and both formatters, the home rule, `E-ABSTRACT` at literals, constructors, fields, patterns, `cases` and updates, no derived instances, the interface digest, the goal note; `docs/syntax.md`, the guide, a `docs/codes/` page, accept and reject examples | Opus (syntax and elaborator) | 90 min |
| 2 | Bag: `Bag.toMap` and its lemmas, the three days still on `.counts`, mark abstract | Sonnet | 45 min |
| 3 | Set, then Map (with the five examples) | Sonnet | 45 min each |
| 4 | The leak and coverage reports, after SW-2037 (`@[internal]`) | Sonnet | 45 min |
| 5 | `Aoc.Common` and roguelike types, case by case | Sonnet | per type |

Stage 1 alone changes nothing for users; stage 2 is the first visible slice, and tests
whether §5.4's checklist is enough.

## 6a. D3868: compute on values, not on variables

Added 2 December 2026. It replaces option B's "bodies compute" and §5.2's goal note;
§5.1, §5.3's elaborator check and §5.4-§5.5 stand. Matt (2 Dec): "whatever we need to
reason about the implementation as an abstract type should be provided by the lemmas".

### The rule

Outside an abstract type's home, the home's functions (**sealed** below) compute only
inside a **closed computation**: an equation whose two sides have no variable in them
and whose type is data all the way down, with no function type inside it and not `Prop`
or `Type` itself (`Nat`, `Bool`, `List (Nat, Text)`, `Bag Nat`; not `Bag Nat → Nat`).
Everywhere else a call of one is stuck, like a call of a
function variable: `(bag.add 3).count 3`, `(Bag.empty.add x).count x` and `Bag.fromList
[x, ..xs]` stay exactly as written, and a proof about them uses a lemma. A value is
"closed" by what the term mentions, so `let b := [1, 3].toBag` then `b.count 3` is a
value, and a goal that becomes closed after `rewrite h` is one too.

### The mechanism: what exists, plus three elaborator rules

The checker already has the hard part [checked]. `opaque def` makes a call neutral in
the kernel's one evaluator (`value.rs:4570`, `hidden`), which conversion, the unifier,
`rewrite`, `match`/`cases`, `walk` and `byComputing` all compute through, so one switch
covers them. A declaration's `unfolding` list is the kernel-checked way back
(`docs/core.md`, "Opaque definitions", rules 1-4); tests and `run` ignore opacity (rule
5); and the elaborator and kernel already single out a closed `byComputing` ("no
unknown or variable left in either" side, `check.rs:8047`).

On a scratch type with `opaque def` functions (`Tally.empty`, `.add`, `.count`)
[measured]: a test of `(Tally.empty.add 3).count 3 == 1` passes; the same as a theorem
by `byComputing` fails without a list and checks with `unfolding Tally.count`; `∀ t,
(t.add 3).count 3 = t.count 3 + 1 := byComputing` fails, showing the goal as written. So:

1. **Sealing.** Each `def` in an abstract type's home is checked as `opaque def`, with
   the home's earlier functions in its `unfolding` list; the home's theorems get the
   same list. Inside the home, proofs unfold on variables as today.
2. **No way in from outside.** Outside the home, `unfolding f` and the generated
   `f.unfold` / `f.eqN` of a sealed `f` are `E-ABSTRACT` (today `rewrite
   Tally.bump.unfold` from another namespace checks [measured]).
3. **Closed computations get the list automatically.** Where the elaborator must prove
   a closed computation that mentions a sealed function (a `byComputing`, a `decide`,
   the last step of a `rewrite`), it lifts it into a generated theorem of its own, whose
   list is every sealed function the computation can reach, and uses that. The list
   must be the whole reach: with `Tally.bump` calling an opaque `base`, `unfolding
   Tally.bump` alone is stuck on `base` [measured].

**Where it is checked.** All three rules are the elaborator's; the kernel is not
changed, and sees only `opaque` marks and `unfolding` lists, under today's rules. So it
is sound for §5.3's reason: only fewer proofs are accepted.

**Is the line robust?** The kernel's opacity is absolute, so no trick inside a proof (a
`let`, a lambda, a helper) unfolds a sealed function; the only door is rule 3. A list
covers a whole declaration, so the door must be narrow: with a list, `(t => (t.add
3).count 3) = (t => …) := byComputing` checks today [measured], a fact about a variable
written as a closed term. Hence "data all the way down": such a term computes to plain
data, and comparing data never goes under a binder. Two parts of a value are not looked
at, since nothing about a variable can be learnt from them (`first_order`, SW-5554): a
constructor's proof fields, which conversion compares irrelevantly (rule I), and
`Quot.mk`'s type and relation, which nothing reads back out of a value (the
representative must still be first-order data). Stating rule 3's
theorem as `term = the value the elaborator computed` closes the one contrived case
left (both sides stuck on the caller's own opaque function applied to lambdas)
[inferred].

**What it doesn't reach.** (a) A value inside a goal with variables elsewhere: `n + [1,
3].toBag.count 3 = n + 1 := byComputing` fails (the probe's `openSub` [measured]); the
user states the closed part first (`let three: [1, 3].toBag.count 3 = 1 :=
byComputing`) and rewrites. The elaborator could do that step itself; build it only if
the pilot meets the case. (b) Types: a signature is checked with every opaque
definition hidden, so `Vec [1, 3].toBag.size Nat` is not `Vec 2 Nat`; no such use is
known [not measured].

**The alternative, a kernel rule** ("a sealed call unfolds when all its arguments are
closed values") reaches (a) and (b), but makes the kernel's evaluator walk each
argument (a whole map, at every `add` of a fold) or keep a closed bit on every value,
for a rule that guards no soundness property. Not recommended; it could replace rule 3
later without changing what users write.

**Cost on today's checks** [inferred]: none without an abstract type. With one, a stuck
call is compared by its arguments, not unfolded into the map, which is cheaper; closed
computations do today's work. Each sealed function's hash changes once (the opaque flag
is hashed); the `abstract` mark itself stays out of hashes (§5.2).

### Is it the right balance? [measured, by grep; the real count needs a run]

- Outside std, no proof names a generated equation of a Bag, Set or Map function
  (`Bag.f.unfold`, `.eqN`: 0 lines in `aoc`, `games`, `tools`, `examples`).
- Unfolding on a variable is mostly useless for these types already:
  `(bag.add 3).count 3 = bag.count 3 + 1 := byComputing` fails today, stuck in `Map`'s
  quotient (§2.3). Of Bag's 47 theorems, three are `byComputing` over a variable
  (`countEmpty`, `sumEntries`, one `calc` step), all in the home.
- 30 AoC files use Bag. Which of their proofs lean on an unfolding without naming it
  (a `byComputing` that silently opens `Bag.singleton`) grep can't find. The
  measurement is stage 1's first step: mark Bag's functions `opaque` in a scratch std
  and check those 30 files (a verifier or Overmind job); each failure is a missing lemma.
- Where unfolding on a variable *is* useful, a lemma states it better. Two kinds:
  - a function written with other API functions: `Bag.singleton x = Bag.empty.add x`,
    `bag.add x = bag.addCount x 1`. One named theorem each, `byComputing` in the home.
  - a function over a list or number, one step per case: `[].toBag = Bag.empty` and
    `[x, ..xs].toBag = xs.toBag.add x`. **Std has neither today** (no `fromListCons`,
    `fromListNil` or `toBagCons` under `std/Bag` [measured]); callers get there through
    `Bag.countFromList` and `Bag.ext`, or by unfolding to `foldLeft`.

**The completeness rule**, replacing §5.4's items 2-4 (1, 5 and 6 stand). An abstract
type names its **primary readers**, the functions that decide a value (`count` for
Bag, `get` for Map, `contains` for Set), and owes:

1. **Extensionality** over them (`Bag.ext`).
2. **Every other function through them**: for a function returning the type, each
   primary reader of its result (`countAdd`, `countAddOther`, `countTake`,
   `countFromList`); for any other reader, a statement in terms of the primary ones
   (`containsReads`, `memEntries`, `sizeToList`).
3. **Case equations**: for each function taking a list, number or option, one equation
   per constructor of that argument, in API terms (`toBagNil`, `toBagCons`).
4. **Defining equations between API functions** (`singletonAdd`), as named theorems.
5. **Nothing else.** No lemma's statement mentions a hidden field or constructor (the
   leak report of §5.4), and generated `f.unfold`s are not part of the API.

Why that is enough [inferred]: by 1, an equation between two values is an equation
between primary readings; by 2-4 every reading of an API expression rewrites to
readings of its variables; closed terms compute. A report can test it: the home's
theorems after its core block (ext and the reader lemmas) should check with the
functions sealed against *them* too.

### Goals and errors

A stuck goal prints as the user wrote it, so §5.2's goal note and its "doesn't paste
back" exception are not needed. The message, extending today's `E-REFL` notes:

```
[E-REFL] `byComputing` can't prove this
  `(bag.add 3).count 3` and `bag.count 3 + 1` aren't equal
  Note 1: `Bag.count` and `Bag.add` are functions of the abstract type `Bag`. Outside
          `Std.Bag` they compute only on values with no variables in them; `bag` is a variable
  Note 2: lemmas about `Bag.count` of `Bag.add`: `Bag.countAdd`, `Bag.countAddOther`, `Bag.countAddAny`
  Note 3: if none says what you need, a lemma is missing from `Bag`: add it in `Std.Bag`,
          stated with `Bag`'s functions only
```

Note 2 lists the home's theorems whose statements mention the stuck functions. For
case (a) above, Note 1 says which part is a value and to state it on its own.

### Tests, examples and instances

- **Tests and `run`**: unchanged, opacity is ignored while a program runs [measured].
- **Examples** (`theorem X.yExample: [1, 3].toBag.count 3 = 1 := byComputing`) and
  **instances on concrete values** (`([1, 3].toBag == [3, 1].toBag) = True`) are closed
  computations: rule 3. `show` runs. `decide` on a closed proposition should take the
  same route [inferred: check in stage 1 how `decide`'s term is built].
- **Instances can't be sealed** (`opaque instance` is `E-PARSE`), so an instance in the
  home must be written with sealed functions. `Bag.instOrd` is `Ord.byKey (bag =>
  bag.counts) …` (`Bag.sw:166`), which would unfold `a < b` to a comparison of maps for
  callers; it becomes `Ord.byKey Bag.toMap …` or goes through a sealed function. The
  leak report should cover instances.

### Precedent [cited, fetched 2 December 2026]

No system read does exactly this (bodies hidden, closed data computations let through
automatically). The nearest:

| System | What it does | Like this? |
| --- | --- | --- |
| Rocq's kernel [R2] | A `fix` reduces only "when the structural argument … starts with a constructor", a restriction "needed in order to keep strong normalization" | By the argument's shape, but its head only, and for termination, not abstraction |
| Lean, `decide` [L5] | Works by "reducing that instance to evaluate the truth value"; "The target is not allowed to contain local variables or metavariables" | A closed-only evaluator. Whether it unfolds irreducible definitions [L3] was not on the page [unverified] |
| Dafny [D2, D3] | Functions unroll "only once"; opaque ones "behave like uninterpreted functions"; a later encoding "lets the SMT solver evaluate 'safe' function applications while guarding against matching loops for others" | Closest in spirit: automatic computing where it is safe. That "safe" means literal arguments is in the paper's body, which I couldn't fetch [unverified] |
| Agda, `opaque` [A3] | "Outside of `opaque` blocks, these behave like postulates"; the unfolding set "is per-*block*"; opaque definitions "do not reduce in type signatures, even inside opaque blocks" | Stitchwort's `opaque def`, including the types rule. No exception for closed terms on the page |

Lean's smart unfolding looks like the same idea in its elaborator, not unfolding into
a stuck `match` [inferred from one docstring]: "`match` expressions marked with
`markSmartUnfoldingMatch` (*) must be reduced" [L4]. Lean 4.9's irreducible
well-founded definitions [L3] and Rocq's `Qed` [R3] are the designs this rule is
measured against (read by the orchestrator, not re-read here). F\*'s `normalize_term`
was not read [unverified].

### Process: a lemma found missing mid-proof

Recommended: **the lane adds it, in the same lane**, when it is a theorem, not a new
function; its statement uses only the type's public functions (the leak check); it
goes in the type's std file with a doc comment; and the lane's report lists it, so
review reads the statement as it does any new theorem (D2436). The lane **stops and
reports** when the fact needs a new function or can only be stated with the
representation: those are API design. Stopping for every lemma would stall a day on a
one-line theorem; Matt: "if we don't have a lemma, we can always upgrade the standard
library".

**Cost** [estimated, agent time]: stage 1 of §6 grows from 90 to about 150 minutes
(Opus): sealing, the two refusals, rule 3's theorem, the message. Stage 2 (Bag) grows by
the measurement run and its lemmas: `toBagNil`, `toBagCons`, `singletonAdd`, `Bag.instOrd`.

## 7. Questions for Matt

- **D3867: add `abstract type`, one switch per type?** *Problem:* callers reach inside
  library types (Bag 28 lines or more, Set 14), which hides missing API and ties them to the
  representation. *Change:* `abstract type T`: outside T's home (its declaring
  namespace and those beneath; in std, the type's own namespace) building, field
  access, matching and updating are `E-ABSTRACT`; no way in from outside. *Should do:*
  a missing function is an error at the first caller; std can change a representation
  behind its lemmas. [rec: yes, with the word `abstract`: OCaml's, Agda's and Dafny's
  for this; `opaque` already means "the body doesn't unfold", and `private` would
  suggest the type's name is hidden]
- **D3868: do the type's functions still compute for outside proofs?** (§6a; this
  replaces the first answer, "names only".) *Problem:* if bodies compute everywhere,
  outside proofs can lean on how a function is written, and goals show the insides
  (`Quot.lift …`); if they never compute (Agda, Rocq, Lean's modules),
  `[1, 3].toBag.count 3 = 1 := byComputing` breaks outside std. *Change:* outside the
  home, the type's functions compute on values and are stuck on variables: tests,
  examples and `byComputing` on a closed computation work as now; a proof about a
  variable bag uses the lemmas, and neither `unfolding` nor `f.unfold` opens the
  functions from outside. Built from `opaque def` and `unfolding` lists, which exist;
  no kernel change. *Should do:* callers' proofs depend only on the lemmas, so std can
  change a representation by re-proving them; stuck goals read as written, with the
  lemmas named. *Costs:* about an hour more in stage 1 [estimated]; std owes the
  lemmas of §6a's completeness rule (for Bag, at least `toBagNil`, `toBagCons`,
  `singletonAdd`); a value inside a goal that has variables elsewhere must be stated on
  its own first; how many AoC proofs break is not known until the stage 1 run over
  the 30 files that use Bag. [rec: yes, values not variables]
- **D3870 (number to confirm): may a lane add a missing lemma to an abstract type
  itself?** *Problem:* sealed functions make a missing lemma a hard stop in the middle
  of a proof. *Change:* the lane adds it in the same lane if it is a theorem stated
  with the type's public functions only, in the type's std file, and listed in its
  report for review; it stops and reports if it needs a new function or the
  representation. *Should do:* no lane waits on a one-line lemma; the API's shape
  stays reviewed. [rec: yes]
- **D3869: migrate std's Bag, Set and Map (stages 2-3), and leave Text open?**
  *Problem:* the feature does nothing until types use it, and each migration adds API
  first. *Change:* Bag as the pilot, then Set and Map; Text stays a visible list of
  characters. *Should do:* the AoC lines of §2.3 move onto new std lemmas, about 10 new std
  functions and lemmas [estimated]. [rec: yes]

Settled here as recommendations, not questions: no per-field privacy; invariants go in
proof fields, starting with `Boxes`; the elaborator enforces it and the kernel is
unchanged; not in content hashes, in the interface digest; no derived instances for an
abstract type; the two std reports of §5.4.

## Sources

Fetched 2 December 2026.

- [L3] Lean 4.9.0 release notes (well-founded definitions irreducible by default; `seal`, `unseal`): <https://lean-lang.org/doc/reference/stable/releases/v4.9.0/> (read by the orchestrator)
- [L4] Lean API, `Lean.Meta.WHNF`, `smartUnfoldingReduce?`: <https://lean-lang.org/doc/api/Lean/Meta/WHNF.html>
- [L5] Lean reference, tactic reference, `decide` (from character 200,000; the entry was cut off after its first paragraphs): <https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/>
- [A3] Agda 2.6.4 manual, "Opaque definitions": <https://agda.readthedocs.io/en/v2.6.4/language/opaque-definitions.html>
- [R2] Rocq manual, "Inductive types and recursive functions", the fixpoint reduction rule (from character 100,000): <https://rocq-prover.org/doc/master/refman/language/core/inductive.html>
- [R3] Chlipala, CPDT, "General Recursion" (`Qed` against `Defined`): <https://adam.chlipala.net/cpdt/html/GeneralRec> (read by the orchestrator)
- [D2] Dafny, "Dafny compilation to Boogie" (fuel, opaque functions): <https://dafny.org/dafny/Compilation/Boogie>
- [D3] Amin, Leino and Rompf, "Computing with an SMT Solver" (TAP 2014), abstract only: <https://www.microsoft.com/en-us/research/publication/computing-smt-solver/>
- [L1] Lean reference, "Source Files and Modules": <https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/>
- [L2] Lean reference, "Inductive Types" (structure constructors, private fields): <https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/> (first 100,000 characters read)
- [A1] Agda manual, "Abstract definitions": <https://agda.readthedocs.io/en/latest/language/abstract-definitions.html>
- [A2] Agda manual, "Module System" (private definitions): <https://agda.readthedocs.io/en/latest/language/module-system.html>
- [R1] Rocq manual, "The Module System": <https://rocq-prover.org/doc/master/refman/language/core/modules.html>
- [H1] Haskell 2010 Report, chapter 5, §5.2 and §5.8: <https://www.haskell.org/onlinereport/haskell2010/haskellch5.html>
- [Ru1] The Rust Reference, "Visibility and privacy": <https://doc.rust-lang.org/reference/visibility-and-privacy.html>
- [O1] OCaml manual 5.3, "The module system": <https://ocaml.org/manual/5.3/moduleexamples.html>
- [I1] Idris 2 tutorial, "Modules and namespaces": <https://idris2.readthedocs.io/en/latest/tutorial/modules.html>; its "used at compile time (e.g. to prove a theorem)" remark is quoted in `opaque-definitions.md` §4
- [F1] F\* book, "Interfaces": <https://fstar-lang.org/tutorial/book/part3/part3_interfaces.html>
- [F2] F\* wiki, "Qualifiers for definitions and declarations": <https://github.com/FStarLang/FStar/wiki/Qualifiers-for-definitions-and-declarations>
- [D1] Dafny reference manual, export sets: <https://dafny.org/latest/DafnyRef/DafnyRef> (first 200,000 characters read)
- [Is1] Isabelle/HOL, theory `Typedef`: <https://isabelle.in.tum.de/library/HOL/HOL/Typedef.html>

**Unverified:** whether Lean's kernel or only its elaborator enforces module privacy;
whether Rocq's sealing is checked by its kernel; whether F\* has a way past an
interface (its `friend` declarations weren't on the pages read); how Isabelle users
hide `Rep` and `Abs` in practice (the Lifting and Transfer tools weren't read). Rows
marked † rest on `opaque-definitions.md`'s sources, read on 25 October, not today.
