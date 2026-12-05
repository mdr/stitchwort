# Proposal: `⊆`, `∪` and `∩`

**Status:** proposal, 3 December 2026, for Matt's decisions D3930 to D3932. Ticket SW-5731.
Written against `main` at `d1e55f903`. A paper design: nothing here was built or run, and
every "should work" below is from reading the code. Migration cost (hashes, snapshots,
sweeps) is not counted; options are judged by where they end up (D2303).

**Decided** (Matt, 3 Dec 2026): D3930 the proposition, D3931 lawful interfaces, D3932 Unicode
only. **Stage 1 (`⊆`, `⊇`) is built** (SW-5735), as §2 P describes, with three things this
note left open now known:

- **The decision of `if h: a ⊆ b`.** An instance whose conclusion is a `∀` is found by the
  decision search, but only while neither side computes: the search matches instances against
  what the proposition computes to, and with a constant on a side (`asked ⊆ allowed`, `allowed`
  a definition) each membership computes past the instance's shape (`E-AUTO-NONE`). So the
  fallback of §2 P is used: for `if h: a ⊆ b` on two sets or two lists `subset.rs` names the
  instance (`Set.decSubset`, `List.decSubset`). Inside a larger condition (`a ⊆ b ∧ p`) the
  search still decides it only when neither side computes.
- **Binder names are not hashed** (§10): `xs ⊆ s` and `∀ (y ∈ xs) => y ∈ s` have one hash
  (`hash_stability::subset_hashes_as_the_long_form`).
- **`tools/fmt`** refuses a file with either symbol without a change: its lexer fails on any
  character past ASCII that `Tok.unicodeAlias` doesn't list (`tools/fmt/src/Syntax/Lexer.sw`,
  `item`).

**Stage 2 (`∪`, `∩`) is built** (SW-5736), as §3 C and §4.1 describe: `Union` and `Intersect`
in `std/Set/Operators.sw` with `Set`'s instances and laws, the operators elaborated in
`crates/elab/src/set_operators.rs` through the dictionary as `+` is, so on sets `a ∪ b` is the
term `Set.union a b` (`hash_stability::union_hashes_as_the_call`). Two things this note left
open:

- **The interfaces keep one parameter**, though since SW-6037 an interface may take further
  type parameters that the first determines, so `interface Union (s: Type) (item: Type)` could
  now carry a member law. It was not done, for two reasons. An interface with determined
  parameters can't have a superclass (`interfaces.rs`, "can't have a superclass"), so
  `Intersect` could no longer have `Union` as its parent, and its absorption laws, which
  mention both operations, would need `Union` asked for separately at every use. And `∈` is
  still closed to the four built-in containers (§1), so a member law would have to go through
  a membership field of the interface's own (`mem: item → s → Prop`), which `x ∈ s` on a
  user's type wouldn't mean; the law would tie `∪` to that field, not to `∈`. The member facts
  stay each type's lemmas (`Set.containsUnionIff`), as §3 says. Revisit with `∈` through an
  interface (§10).
- **The laws' names on `Set`** are `Set.unionAssoc`, `Set.unionComm`, `Set.unionSelf`,
  `Set.intersectAssoc`, `Set.intersectComm`, `Set.unionAbsorbs` and `Set.intersectAbsorbs`,
  proved by `Set.ext` and the `Bool` lemmas (`Bool.orSelf`, `Bool.orAndSelf`, `Bool.andOrSelf`
  are new in `std/Bool/Bool.sw`). `tools/fmt` refuses a file with either symbol, unchanged:
  `Tok.unicodeAlias` doesn't list them.

Related notes: [logic-notation.md](logic-notation.md) (`∈`, D1200 to D1211, which refused
these symbols), [subtraction.md](subtraction.md) (the lawful-operator precedent, D3883),
[bool-as-proposition.md](bool-as-proposition.md) (a test as a proposition, readings).

Paths under `std/` are `crates/elab/src/std/`.

## 0. Summary

**The problem.** Statements about sets are written the long way. "Everything settled is
still in the larger set" is `∀ (state ∈ settled) => state ∈ more` (`std/Graph/Search.sw:201`),
and a union inside a statement is `key ∈ Set.union a b` (`std/Set/Spec.sw:520`). The lexer
refuses the symbols a reader expects, saying "there are no set operators"
(`crates/syntax/src/lexer.rs:1479-1492`).

**The change.** Three operators, and `⊇` as the mirror of `⊆`:

- **`a ⊆ b`** is a relation about members and sits beside `∈`. It is the proposition
  `∀ (x ∈ a) => x ∈ b`, the same term as the long form. Where a `Bool` is expected
  (`if a ⊆ b`, a `filter`, a test) it is the test `a.isSubset b`, as `x ∈ xs` is
  `xs.contains x` there.
- **`a ∪ b`** and **`a ∩ b`** are operations that make a value and sit beside `+` and `-`.
  They go through two small interfaces with laws, `Union` and `Intersect`. `Set` is an
  instance; on a `Set` the terms are `Set.union a b` and `Set.intersect a b`, as today.

**What it should do.**

- `theorem grows ∀ (a b: Set Nat): a ⊆ a ∪ b` is accepted, and a goal or hover shows it
  that way.
- The 32 statements already of the shape `∀ (x ∈ a) => x ∈ b` (23 in std, 8 in `aoc/`, 1 in
  `tools/`; counted by pattern, single-line statements only) can be written `a ⊆ b` with
  the same term, and their proofs and callers are untouched: `sub x member` still applies
  the hypothesis.
- `if seen ⊆ allowed then …` runs `Set.isSubset`.
- `m1 ∪ m2` on two `Map`s is an error that says why: `Map.union` keeps the first map's
  value, so the order matters, and `∪` promises it doesn't.
- A project's own set-like type (a record wrapping a `Set`, the house style for domain
  types, D2363) gets `∪` and `∩` with one instance each.

**What it costs.** One new elaborator module the size of `membership.rs`, two interfaces
and about eight short law proofs for `Set`, printer and lexer changes, and the first
operators with no ASCII token (D3932). The self-hosted formatter refuses files that use
them until Matt moves them into a slice.

## 1. What happens today

- **The symbols are errors.** `⊆ ⊂ ⊇ ⊃ ∪ ∩ ∖ ∅` are in the lexer's `UNSUPPORTED` table
  (`lexer.rs:1467-1492`); `examples/reject/logic-unicode-subset.sw` pins the message.
  `docs/syntax.md:48` lists `⊆` and `∪` among the symbols that are "an error saying what to
  write instead".
- **`∈` is decided by the container's type, in the elaborator, with no interface**
  (`crates/elab/src/membership.rs`). `container_kind` (`membership.rs:215-300`) infers the
  right side and accepts four types by name: `List`, `Map`, `Std.Set`, `Std.Bag`; anything
  else is `E-TYPE-MISMATCH`. On a list the proposition is `List.Mem x xs`; on the other
  three it is `c.contains x = True`, built as the expression `c.contains x` and elaborated
  (`membership.rs:397-417`), so the term and hash are the long form's.
- **Its two levels.** `check_member` (`membership.rs:168-206`) looks at the expected type:
  where a `Bool` is expected a set's `x ∈ s` is `s.contains x` itself; a list's is the
  proposition, which the `Bool` position then decides through the instance `List.decMem`
  (`std/List/Toolkit.sw:636`), whose test is `xs.contains x`.
- **`<` works the same two ways, through an interface.** `x < y` is `Ord.lessThan x y`, a
  proposition, with its decision `decLessThan` in the same dictionary
  (`std/core/Ord.sw:22-36`; `numbers.rs:2116-2123`). `if h: x < y` finds the decision
  (`check.rs:8811`, `auto.rs:1205`).
- **A decision is any `instance` returning `Decidable …`**, matched by unifying its
  conclusion with what the proposition computes to (`auto.rs:1262-1272`). The ones in std
  are on named relations (`List.Mem`, `m ≤ n`, `List.Sorted`); `Decidable.not`,
  `Decidable.and` and `Decidable.or` combine them (`std/core/Decidable.sw:136-205`).
- **A `Bool` where a proposition is expected is `b = True`** (D3482, `docs/syntax.md`
  "A `Bool` as a proposition"), and a `@[reading]` theorem says what such a test fact means.
  `Set.isSubset` has one already: `Set.isSubsetReads: Set.isSubset a b ↔ ∀ (key ∈ a) => key ∈ b`
  (`std/Set/Spec.sw:455`), with `isSubsetIntro` and `isSubsetElim` (`Spec.sw:431-442`).
- **The functions.** `Set.union`, `Set.intersect`, `Set.difference` (`std/Set/Set.sw:83-90`),
  `Set.isSubset` (`Spec.sw:415`, defined as `Set.all a (key => key ∈ b)`), and the lemmas
  `containsUnionIff`, `containsIntersectIff`, `containsDifferenceIff` (`Spec.sw:519-539`).
  Two sets with the same members are equal: `Set.ext`, `Set.extIff` (`Spec.sw:36, 495`).
  `Map.union` keeps the first map's value where both have a key (`std/Map/Map.sw:184-188`).
  `Bag` has no union, intersection or subset (`std/Bag/Bag.sw`). Lists have none either.
- **What people write.** Subset as a statement is almost always the `∀` form, used by
  applying it: `Set.sizeSubset … (subset: ∀ (key ∈ b) => key ∈ a)` (`Spec.sw:832`),
  `List/Attach.sw:15`, `List/SortLemmas.sw:1617`. `isSubset … = True` as a statement appears
  twice outside std (`aoc/src/Aoc/Year2024/Day08/Proofs/Part2.sw:271`). In code, `aoc/` has
  about 13 unions, 17 intersections and 2 `isSubset` calls.
- **An interface has one parameter, a type** (`docs/syntax.md`, "Interfaces":
  `E-INTERFACE-SHAPE`). So an interface over a collection type `s` cannot name the type of
  `s`'s elements, and cannot state a law about members such as
  `x ∈ a ∪ b ↔ x ∈ a ∨ x ∈ b`. This shapes §2 and §3.

## 2. `⊆`: what it means (D3930)

Three designs.

### T. The test: `a ⊆ b` is `a.isSubset b`

A `Bool`; in a statement it is `Set.isSubset a b = True` by the usual rule, read through
`Set.isSubsetReads`. This is what `x ∈ s` does on a set, and it is the least work: no
decision to find, and `if h: a ⊆ b` works as any test does.

Against: it is not what statements say today. A hypothesis `sub: a ⊆ b` could no longer be
applied (`sub x member`); it would be `sub.read x member`. The 32 existing statements would
not be `⊆` unless their callers changed. And a list would need `List.isSubset`, which needs
`DecEq` on the elements even in a pure statement.

### I. A relation in an interface, as `<` is in `Ord`

`interface Subset (s: Type) = { subset: s → s → Prop, decSubset: …, refl, trans }`.

Against: the interface can't say what `subset` has to do with `∈` (one parameter, §1), so a
generic function over it knows only that it is a preorder. And `⊆` would be open to user
types while `∈` is closed to four, which is the wrong way round.

### P. The proposition about members (recommended)

`a ⊆ b` is `∀ (x ∈ a) => x ∈ b`, built in the elaborator from the two sides as `x ∈ c` is
(a new `subset.rs` beside `membership.rs`), so each `∈` inside it follows today's rules.

- **Same term as the long form.** It is the bounded binder's lowering
  (`∀ (x: _) => x ∈ a → x ∈ b`, D3841). A statement rewritten from the long form to `⊆`
  keeps its term; whether its hash moves depends on whether binder names are hashed, which I
  did not check (it doesn't matter either way, D2303).
- **Used as it is today.** `sub x member` applies it; `x member => …` proves it; `auto`
  already applies a `∀` in scope to a member it can see (`docs/syntax.md`, "Readings", "In
  `auto` and `cases`"), so `h: a ⊆ b` and `m: x ∈ a` give `x ∈ b` with no new tactic work.
  Transitivity is composition: `x m => bc x (ab x m)`.
- **Any two collections.** Each side is anything `∈` accepts, and they need not match:
  `xs ⊆ seen` with a list and a set is `∀ (x ∈ xs) => x ∈ seen`, which is a statement people
  write now. A right side that is no collection gets `∈`'s error, with a note naming `⊆`.
- **Where a `Bool` is expected**, it is the test: `Set.isSubset a b` for two sets, and
  `a.all (x => x ∈ b)` when the left is a list (or a set against something else), whose
  inner `∈` is a `Bool` by `∈`'s own rule. `List.all` and `Set.isSubset` have readings
  already, so a test fact from `match h: a ⊆ b` reads as the proposition. A `Map` or a `Bag`
  on the left has no `Bool` form in stage 1: an error saying so.
- **`if h: a ⊆ b`** needs a decision of the `∀`. Two instances in std give it:
  `Set.decSubset (a b: Set k): Decidable (∀ (x: k) => x ∈ a → x ∈ b)` with `holds =
  Set.isSubset a b` (from `isSubsetIntro` and `isSubsetElim`), and `List.decSubset` with
  `holds = xs.all (x => ys.contains x)`. Confidence: medium. Instances are matched by
  unification (`auto.rs:1262-1272`), and nothing I read stops a conclusion being a function
  type, but no instance in std has one today. If that fails, `subset.rs` passes the decision
  to `if` itself, as `check_member` picks the test.
- **`a ⊇ b`** is `b ⊆ a`, flipped in lowering, as `>` is `<` flipped
  (`crates/syntax/src/lower/exprs.rs:492`).

What it costs: more elaborator work than T, and `⊆` on two sets is a different term from
`Set.isSubset a b = True`, so the two spellings of "subset" in a statement are different
facts, joined by `Set.isSubsetReads`. A new lint (`subset`, with `membership`'s shape,
`crates/elab/src/lint.rs:467`) suggests `⊆` for `s.isSubset t = True` in a statement and for
the long `∀` form.

**Other systems.** All four provers make subset a proposition about members:

- Lean core has a notation class with no laws, `class HasSubset (α) where Subset : α → α →
  Prop`, and Mathlib's instance for sets is `Set.Subset s₁ s₂ := ∀ ⦃a⦄, a ∈ s₁ → a ∈ s₂`
  ([Init/Core.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Core.lean),
  [Mathlib/Data/Set/Defs.lean](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Data/Set/Defs.lean),
  read 3 Dec 2026).
- Agda's standard library: `P ⊆ Q = ∀ {x} → x ∈ P → x ∈ Q`
  ([Relation/Unary.agda](https://raw.githubusercontent.com/agda/agda-stdlib/master/src/Relation/Unary.agda),
  read 3 Dec 2026).
- Rocq: `Definition Included (B C:Ensemble) : Prop := forall x:U, In B x -> In C x`
  ([Sets/Ensembles.v](https://raw.githubusercontent.com/rocq-prover/stdlib/master/theories/Sets/Ensembles.v),
  read 3 Dec 2026).
- Isabelle/HOL makes `⊆` the order on sets: `subset_eq ≡ less_eq`
  ([HOL/Set.thy](https://raw.githubusercontent.com/isabelle-prover/mirror-isabelle/master/src/HOL/Set.thy),
  read 3 Dec 2026).

The two programming languages make it a test: Python's `set <= other` and
`issubset` ([stdtypes](https://docs.python.org/3/library/stdtypes.html), read 3 Dec 2026),
Haskell's `isSubsetOf :: Ord a => Set a -> Set a -> Bool`
([Data.Set](https://hackage.haskell.org/package/containers/docs/Data-Set.html), read 3 Dec
2026). Design P gives both, by position, as `∈` and `<` do.

## 3. `∪` and `∩`: the mechanism (D3931)

### A. A fixed table in the elaborator, as `++` has

`a ∪ b` is `Set.union a b` when `a` is a `Set`, and an error otherwise, the way `++` picks
`Text.append` or `List.append` by type (`check.rs:8539-8584`). About 15 minutes of work, and
no std changes.

Against: a project's own type can never have `∪`, and domain types wrapping a set are the
house style (D2363). It also leaves "why not `Map`?" to a line in a table.

### B. Interfaces with no laws (Lean core)

Lean: `class Union (α) where union : α → α → α`, `class Inter (α) where inter : α → α → α`
(Init/Core.lean, as above). Every type fits, `Map` included.

Against, as in subtraction.md §2 A: generic code can prove nothing, and it breaks with
`Add`, `Mul`, `Sub` and `Neg`, which carry laws (D3883).

### C. Two interfaces with laws (recommended)

```
interface Union (s: Type) = {
  union: s → s → s,
  unionAssoc: ∀ (a b c: s) => union (union a b) c = union a (union b c),
  unionComm:  ∀ (a b: s) => union a b = union b a,
  unionSelf:  ∀ (a: s) => union a a = a
}

interface Intersect (s: Type) = {
  union: Union s,                                              -- parent
  intersect: s → s → s,
  intersectAssoc: ∀ (a b c: s) => intersect (intersect a b) c = intersect a (intersect b c),
  intersectComm:  ∀ (a b: s) => intersect a b = intersect b a,
  unionAbsorbs:     ∀ (a b: s) => union a (intersect a b) = a,
  intersectAbsorbs: ∀ (a b: s) => intersect a (union a b) = a
}
```

`a ∪ b` is `Union.union a b` and `a ∩ b` is `Intersect.intersect a b`, found as `+` finds
`Add.add`. In words: the order and grouping of a union don't matter, a thing joined with
itself is itself, and the two operations undo each other's additions. (Mathematics calls
this a lattice; `a ∩ a = a` follows from the two absorption laws.)

- **`Set`** is an instance of both: `Set.instUnion` with `union = Set.union`,
  `Set.instIntersect` with `intersect = Set.intersect`. Each law is `Set.extIff` plus
  `containsUnionIff` or `containsIntersectIff` and a line of logic. With the instance known,
  the operator builds the instance's field projected, as `-` on `Mod` builds `Mod.sub i j`
  (subtraction.md §3.1; `interfaces.rs:1964-1971`), so `a ∪ b` on sets is the term
  `Set.union a b`: every existing lemma applies, and code that calls `Set.union` by name is
  the same term as code that writes `∪`.
- **`Map` has no instance, and the law is the reason.** `Map.union` keeps the first map's
  value (`Map.sw:184`), so `Map.union a b ≠ Map.union b a` when they disagree on a key.
  `m1 ∪ m2` is `E-INSTANCE-NONE` with a note: "`Map.union` keeps the first map's value where
  both have a key, so it isn't `∪`; write `a.union b`, or `a.unionWith b f` to combine
  them". This is the answer to "left-biased, or not at all": not at all. (Python's `|` on
  dicts and Haskell's `Map.union` each pick a side silently; I did not look up which, and
  it doesn't change the recommendation.)
- **`List` has no instance:** `xs ++ ys` and `ys ++ xs` are different lists, and no
  list-returning union is commutative as an equation. Lists keep `++`, and `xs ⊆ ys` works
  on them (§2).
- **`Bag`** has no union or intersection functions today. If it gets them, the
  larger-count and smaller-count operations satisfy these laws and adding counts doesn't
  (`a ∪ a ≠ a`); adding would be `+`. Not in this design.
- **Map keys** are a set already: `m1.keySet ∪ m2.keySet`.
- **What the laws can't say** is anything about members (§1: one parameter). The member
  facts stay each type's lemmas (`Set.containsUnionIff`), and `⊆` is tied to `∪` by a
  theorem per type (`Set.subsetUnionLeft: a ⊆ a ∪ b`), not by the interface. A generic
  function over `[auto u: Union s]` can reorder and regroup unions and nothing more. That
  is thinner than `Sub`'s payoff, and it is the honest cost of C over A.
- **Not mixed types.** Both sides have one type, as `++`'s do: infer the left, check the
  right against it, and wait while the type is unknown (`check.rs:8539-8555`).

**Elaboration.** `∪` and `∩` are not part of a number group (`numbers.rs:5-13`). A new
`BinOp::Union` and `BinOp::Intersect` are elaborated like `++` for typing and through
`method_call` for the term. `(∪)` and `(∪ extra)` follow "Operator sections".

**Other systems.** Lean, as B above, with the laws in Mathlib's lattice classes under other
symbols (`⊔`, `⊓`), and difference lawful only there: `GeneralizedBooleanAlgebra` has
`a ⊓ b ⊔ a \ b = a` and `a ⊓ b ⊓ a \ b = ⊥`
([Order/BooleanAlgebra/Defs.lean](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Order/BooleanAlgebra/Defs.lean),
read 3 Dec 2026). Agda, Rocq and Isabelle define `∪` and `∩` on predicates by members
(`P ∪ Q = λ x → x ∈ P ⊎ x ∈ Q`; `A ∪ B = {x. x ∈ A ∨ x ∈ B}`; sources as in §2), which a
computed `Set` can't copy. Python: `set | other`, `set & other`, `set - other`. Haskell:
`union`, `intersection`, `difference` and the operator `\\` (sources as in §2).

## 4. Syntax

### 4.1 Precedence

| Level | Operators | Grouping |
|---|---|---|
| 6 | `=` `!=` `==` `<` `<=` `>` `>=` `in` `!in` **`⊆` `⊇`** | none |
| 7 | `\|>` | left |
| 7.5 | `..<` `..=` | none |
| 8 | `++` | right |
| **8.3** | **`∪`** | left |
| **8.6** | **`∩`** | left |
| 9 | `+` `-` | left |

- `⊆` sits with `∈` and `=`: `x ∈ a ∪ b` is `x ∈ (a ∪ b)`, `a ∪ b ⊆ c` is `(a ∪ b) ⊆ c`,
  `a ⊆ b ∧ b ⊆ c` needs no brackets, and `a ⊆ b ⊆ c` is an error as `p <-> q <-> r` is
  (chained comparisons could take it in later).
- `∩` binds tighter than `∪`, as `&&` does than `||`: `a ∪ b ∩ c` is `a ∪ (b ∩ c)`. Lean
  (`∪` 65, `∩` 70), Agda (6, 7) and Isabelle (`Un` 65, `Int` 70) all agree (sources as in
  §2), with `⊆` at their comparison level (50, 4, 50).
- Both are looser than `+` and tighter than `++`, so they never join a number group, and
  `s.insert x ∪ t` and `f a ∪ g b` read as expected.

### 4.2 No ASCII form (D3932)

ASCII is the base syntax and every Unicode operator so far is another spelling of an ASCII
token (D1200, `docs/syntax.md:48`). I found no good ASCII token for these:

- Python's `<=`, `|`, `&`: `<=` on two sets already means `Set`'s `Ord` order
  (`Set.instOrd`, `std/Set/Set.sw:197`), and `|` is the match-arm bar.
- Isabelle's ASCII is the words `Un` and `Int` and `<=` for subset (Set.thy, lines 685 and
  712 at the link in §2). Words would have to be reserved, and `union` and `intersect` are
  function names all over std.
- Lean and Agda have none; the symbols are typed through the editor.

So the recommendation is that these are the first Unicode-only operators, and the ASCII way
to say each is the function it stands for: `a.union b`, `a.intersect b`, `a.isSubset b`,
and `forall (x in a) => x in b`. `docs/syntax.md:48` and the D1200 table gain a line saying
so. The VS Code extension should offer a way to type them (I did not check what it has for
`∈` today).

### 4.3 Left out

- **`⊂` and `⊃`** stay errors, with a better hint: "write `a ⊆ b ∧ a ≠ b`". Half of
  mathematics uses `⊂` for `⊆`, so the symbol misleads whichever meaning it gets.
- **`∖` and `∅`** stay errors for now, with today's hints. A lawful `∖` needs an empty
  value to state its laws (`(a ∖ b) ∩ b` is empty), so the two come together as a third
  interface over `Intersect`, with Mathlib's two laws (§3). subtraction.md §2 C already
  ruled out `-` for difference. Worth doing once the first three are in use; `aoc/` has
  about 7 `.difference` calls and 58 `Set.empty`s. Designed in
  [set-difference.md](set-difference.md) (SW-5740, D3971-D3973), with `Bag`'s operators.
- **`⊈`**: write `¬(a ⊆ b)`.

## 5. Tooling

- **Goals, hovers and messages** print `∀ (x ∈ a) => x ∈ b` as `a ⊆ b`, whichever way it
  was written, when `b` doesn't mention `x` (`crates/core/src/pretty.rs`, beside the bounded
  binder's rule at 1242, D3843). It reads back as the same term. `Union.union a b` and
  `Set.union a b` print as `a ∪ b`, as `Add.add` and `Nat.add` print as `+`
  (`pretty.rs:2416, 2469`); likewise `∩`.
- **`Set.isSubset a b = True` does not print as `a ⊆ b`.** It prints as `a.isSubset b`, as
  now: under design P, `a ⊆ b` in a statement is a different term, and printing must read
  back as what it printed. (Under design T it would print as `⊆`.)
- **Hover** on `⊆` shows the proposition and, in a `Bool` position, the test it ran; on `∪`
  and `∩` the instance's function, through `note_operator` as `++` does (`check.rs:8575`).
- **Proof support.** Nothing new is needed for `⊆` (§2 P). `byFacts` treats a local `∀` as a
  fact and applies it (`docs/syntax.md`, "`byFacts`", phase 2), so `byFacts` proves
  `x ∈ c` from `a ⊆ b`, `b ⊆ c` and `x ∈ a`. Members of a union still need the lemma:
  `byFacts [Set.containsUnionLeft]`. `cases` and `arithmetic` are unaffected. A `rules` set
  of the `contains…Iff` lemmas for `rewrite repeatedly` would be the natural next step; not
  designed here.
- **Lemma search** (`stitchwort search`): statements using `⊆` are the `∀` term, so they
  are found as before.
- **Lints.** `subset` (§2). The `membership` lints are unchanged.

## 6. Cost

- **Lexer:** four tokens (`⊆ ⊇ ∪ ∩`) out of `UNSUPPORTED` (`lexer.rs:1479-1489`);
  `examples/reject/logic-unicode-subset.sw` moves to accept. `Tok`, the parser's operator
  levels (`parser.rs:933-973`), two `NodeKind`s or the existing binary node, lowering
  (`lower/exprs.rs`, `lower/sections.rs`).
- **Elaborator:** `subset.rs` (about the size of `membership.rs`, 423 lines, minus the
  range cases); `∪`/`∩` in `check.rs` beside `append`; `effects.rs:4768-4790` and
  `lint.rs:2173` list binary operators and need the new ones.
- **Std:** two interfaces in `std/Set` (not core: nothing in core needs them), two instances
  and eight laws; `Set.decSubset`, `List.decSubset`; a handful of lemmas (§8 stage 3).
- **Printer:** §5.
- **Kernel:** untouched; `docs/core.md` needs no change.
- **The Rust formatter** (`crates/fmt/src/spacing.rs:216`, `parens.rs`): spacing and
  bracket rules for four binary operators, as for `∈` and `++`.
- **The self-hosted formatter** (`tools/fmt`) has its own lexer and token type
  (`tools/fmt/src/Syntax/Token.sw:71`), with proofs over them. It should refuse a file
  with any of the four, as it does other constructs outside its slices (D3688). Its lexer
  must be read to confirm it refuses an unknown symbol rather than passing it through; if
  it needs a change to refuse, that change is in stage 1. Taking the operators into a slice
  is scope, Matt's (D3704), and not proposed here.
- **Docs:** `docs/syntax.md` (line 48, "Logic notation", the precedence table, "Operator
  sections", "Interfaces"), guide chapters 5 and 10 with checked examples, and a short
  feature-tour page (`web/guide/`): a newcomer would enjoy `a ⊆ a ∪ b`.

## 7. Questions for Matt

- **D3930: is `a ⊆ b` the proposition about members, or the test?** The problem: "subset"
  can be the statement `∀ (x ∈ a) => x ∈ b`, which proofs apply directly and 32 statements
  already spell out, or the `Bool` test `a.isSubset b`, which is simpler to build but makes
  every use go through `.read`. The change: the proposition, with the test where a `Bool`
  is expected, as `∈` on a list and `<` work (§2 P). What it does: existing statements
  become `⊆` with no change to their proofs or callers, and it works on lists and across
  a list and a set. [rec: the proposition.]
- **D3931: do `∪` and `∩` carry laws?** The problem: a fixed table gives them to `Set`
  only; lawless interfaces give them to anything, including `Map`, whose union silently
  prefers one side. The change: `Union` and `Intersect` with the order, grouping and
  absorption laws (§3 C). What it does: `Set` and a project's own set-like types get the
  operators, `Map` and `List` are refused with the reason, at the cost of eight short
  proofs per instance. [rec: yes, lawful, as D3883 decided for `-`.]
- **D3932: Unicode only?** The problem: every operator so far has an ASCII spelling
  (D1200), and there is no good one for these (§4.2). The change: `⊆ ⊇ ∪ ∩` have none; the
  ASCII way is the named function. What it does: the first exception to "ASCII is the base
  syntax". [rec: yes, Unicode only; the alternative I'd pick second is no operators at all,
  not invented ASCII digraphs.]

D3933 is unused.

## 8. Calls I made

- `⊆` and `∪`/`∩` use different mechanisms on purpose: a relation about members follows
  `∈` (the elaborator, by the collection's type), an operation that makes a value follows
  `+` (a lawful interface). One interface for all three can't be stated (§1).
- `⊇` is in, as `⊆` flipped. `⊂`, `⊃`, `⊈`, `∖` and `∅` are out for now (§4.3); `∖` with
  `∅` is the follow-up worth a decision later. Matt asked for three operators; this is the
  three and their mirror.
- `∩` tighter than `∪`, both between `++` and `+`; `⊆` at the comparison level, not
  chained (§4.1).
- `Intersect` has `Union` as its parent, a chain, as `Neg` has `Sub`: no diamonds. A type
  with an intersection but no union can't have `∩`; I know of none in the repo.
- The interfaces live in `std/Set`, not core.
- No instances for `Map`, `List` or `Bag`; no mixed-type `∪`.
- The decision for `if h: a ⊆ b` is an instance if instances with a `∀` conclusion work,
  else supplied by the elaborator (§2 P); the stage 1 lane finds out and says which.
- In a `Bool` position, `⊆` needs a list or a set on the left in stage 1.
- The printer shows the `∀` form as `⊆` always (as D3843 does for bounded binders), and
  never shows `isSubset … = True` as `⊆`.
- Names (`unionSelf`, `unionAbsorbs`, `Set.decSubset`, the `subset` lint) are suggestions.
- This reopens D1208's "there are no set operators" on Matt's request of 3 Dec.

## 9. Tickets to file

In order; each lane runs only the named tests. Stages 1 and 2 both touch the lexer and
parser tables, so they run one after the other; 3 follows 1 and 2; 4 and 5 follow 3.

| # | Stage | Model | Est. | Tests |
|---|---|---|---|---|
| 1 | `⊆` and `⊇`: tokens, precedence, lowering; `subset.rs` (proposition, `Bool` test, error notes); `Set.decSubset` and `List.decSubset`; printer rule; Rust formatter; confirm `tools/fmt` refuses the tokens; `docs/syntax.md`. After D3930 and D3932. | Opus (syntax and core language, D2506) | 50 min | new `examples/accept/subset.sw` (statement, `if a ⊆ b`, `if h: a ⊆ b`, list in set, applying a hypothesis); `examples/reject/subset-*.sw` (not a collection; chained; `Bag` on the left as a `Bool`); `examples/goals/subset.sw` (prints as `⊆`); the `logic-unicode-*` reject examples by name; one parser test and one formatter test by name; the bounded-quantifier goals example, which must still print its own form where the body isn't a membership |
| 2 | `∪` and `∩`: `Union`, `Intersect`, `Set`'s instances and laws; tokens, precedence, lowering, sections; elaboration beside `append`; printer; the `Map` and `List` error notes; Rust formatter; `docs/syntax.md` "Interfaces". After D3931. | Opus | 50 min | `check --std` of the changed `Set` files; `examples/accept/set-operators.sw` (sets, a user type with an instance, `(∪)` in a fold, `x ∈ a ∪ b ∩ c` grouping); `examples/reject/union-map.sw`, `union-list.sw`; a both-ways term check that `a ∪ b` and `Set.union a b` are the same term; `hash_stability` prelude snapshot re-recorded (new std definitions) |
| 3 | Std lemmas stated with the operators: `Set.subsetRefl`, `subsetTrans`, `subsetAntisymm` (to `a = b`), `subsetUnionLeft`/`Right`, `intersectSubsetLeft`/`Right`, `unionSubset`, `subsetIntersect`, `subsetIffUnion` (`a ⊆ b ↔ a ∪ b = b`), `sizeSubset` restated; generic `Union.unionLeftComm` and `Intersect.intersectSelf`. | Sonnet | 30 min | `check --std` of `Set/Spec.sw` and the new file |
| 4 | The `subset` lint with its quick fix, and a sweep of the 32 long-form statements and the `Set.union`/`Set.intersect` calls in statements, in std and `tools/`; `aoc/` is the AoC session's to adopt. | DeepSeek | 30 min | the lint's accept example; `check --std` of each std file touched; hash snapshots compared (terms unchanged expected) |
| 5 | Guide chapters 5 and 10, a feature-tour page, and a way to type the symbols in the VS Code extension. | Sonnet | 30 min | the guide's examples for those chapters, by name |
| 6 | Design ticket: `∖` and `∅` as a third lawful interface (§4.3), and `Bag`'s union and intersection. Written: [set-difference.md](set-difference.md) (SW-5740), with its own stages. | Opus (short note) | 20 min | paper |

## 10. Not covered

- Whether binder names are part of a statement's hash, so whether a swept statement's hash
  moves (§2 P).
- Whether an `instance` whose conclusion is a function type is found by `decide`; read, not
  run (§2 P).
- How `tools/fmt`'s lexer treats a symbol it doesn't know (§6).
- What the VS Code extension offers for typing `∈` today.
- Which side Python's dict `|` and Haskell's `Map.union` prefer; Mathlib's reading of `∪` on
  multisets (§3).
- `∈` through an interface, so user types could have `∈` and `⊆`. It needs an interface
  that can name its elements' type (two parameters, or a type as a field), which is a
  language design of its own.
- Time declarations (`@[time]`) for the test forms: `Set.isSubset` and the `List.all` form
  cost what those functions cost; no new work expected.
