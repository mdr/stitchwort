# Review: derived `==`, `Ord` and `T.ext` with proof fields of any proposition (SW-7726)

Reviewed: branch `lane/SW-7726`, commit 851851ee8d, on base 2c886a3d60, by a
reader who had not seen it (Fable, 24 Dec 2026). Decision reviewed against:
D4187. Method: the diff of `crates/elab/src/derive.rs` and `derive_ext.rs`
read in full, with the planning code around it; one release build of the
branch; probe programs checked on that build and, for "before", on a
compiler of 23 Dec's main. No test suites were run. Probes are beside this
file as `SW-7726-*.sw.txt`.

## Verdict

**Merge after small fixes.** The generator change is right and smaller than
what it replaces. I found no shape where `==` decides less than equality of
the data, none that derived before and doesn't now, and no disagreement
between runners. The fixes are documentation (finding 3) and optional tidying
(findings 4 and 5). Findings 1 and 2 are consequences of the decision that
Matt or the orchestrator should know about; neither needs a code change to
merge.

Fixes before or right after merging:

1. `docs/syntax.md` lines 377 and 2637 still state the old rule (finding 3).
2. Say in `docs/syntax.md`'s `T.ext` entry that a `T.ext` written in another
   namespace from its type now clashes with the generated one (finding 1).
3. Optional: a sentence on `Map.Raw`'s doc (finding 2); remove the dead
   filter in `derive_ext.rs` (finding 4).

The branch is on an older main: the prelude hash snapshot and any example
snapshots touched by later merges need re-recording at the merge.

## Findings, by weight

### 1. A hand-written `T.ext` in another namespace from its type stops checking (run)

Before, a record with a proof field that wasn't an equation got no `T.ext`,
so a program could write its own anywhere. Now the type's namespace has a
generated one, and a `theorem Weight.ext` in a different namespace is
`E-EXTENSION-CLASH` ("`Probe.Types.Weight` already has a `ext` ... give this
one another name"). The message is clear and the fix is to delete the
theorem and use the generated one, whose statement is the same.

Smallest program: `SW-7726-ext-clash-Types.sw.txt` (`namespace Probe.Types`,
`type Weight = { grams: Nat, ok: 1 ≤ grams ∧ grams ≤ 30000 }`) and
`SW-7726-ext-clash-Other.sw.txt` (`namespace Probe.Other`, `theorem
Weight.ext ...`). Run as a two-file project: exit 0 on the base compiler,
`E-EXTENSION-CLASH` on the branch.

What does not break, from the same probe: a `T.ext`, `instance
T.instDecEq` and `instance T.instOrd` written in the type's own module
(`Grade`) are still used in place of the derived ones, with no clash and no
second instance; `test "grades"` passes. An instance can't be written in
another namespace at all (`E-INSTANCE-ORPHAN`, before and after), so "two
instances where there was one" can't happen across namespaces.

In the repo (read and grepped, not checked): `aoc/`, `games/rogue` and
`tools/fmt`, on the branch and on today's main, have no hand-written
`theorem …​.ext` at all, and their only hand-written `DecEq`/`Ord` instances
are `Point.instOrd` and `Cube.instOrd`, each in its type's module, on types
with no proof fields. Nothing there should be affected. I did not run a
check of any of the three projects.

### 2. `Map.Raw` now has `==` and `<`, by the tree's shape (run)

`SW-7726-raw-map.sw.txt`: the same four entries inserted in two orders give

```
same entries: True
as maps: True
as raws: False
raw order: True False
```

This is true of `=` on `Map.Raw` (the trees differ), so nothing is unsound
or wrong, and `Map`'s own hand-written `==` and order on the quotient are
untouched. Can a program reach it by mistake? Not from a `Map`: its `raw`
field is a quotient, and a function out of it must respect
`Map.Raw.Equiv`, which a comparison by shape doesn't, so the kernel would
refuse it. Only a program that names `Map.Raw` itself (`Map.Raw.insert`,
`Map.Raw.empty`: documented, importable functions) can compare two raws,
and before this branch that was `E-INSTANCE-NONE`. I'd add a sentence to
`Map.Raw`'s doc ("`==` on raw maps compares trees, not entries; compare
`Map`s"), and not hold the merge for it. `Map.Tree` already had the same
structural `==` before the branch, so this isn't a new kind of thing.

The other new std instances I read and found unremarkable:
`Http.Status` orders by code, which is what a reader would expect;
`UndirectedGraph`'s `==` goes through `Map`'s and `Set`'s own (by entries),
so equal graphs are equal; `List.Member` compares the value;
`Numbering.Table` compares cells and the spill-over map, which is its `=`;
`ProofBox p` is always equal, correctly. The orders on `Http.Response`,
`Outcome`, `Refusal` and the rest are constructor-then-fields orders with
no meaning a reader would mistake for one.

### 3. Two places in `docs/syntax.md` still give the old rule (read)

- Line 377: "A container's proof field (an equation in a type with `DecEq`,
  not depending on other fields) is left out".
- Line 2637: "... or proofs of equations in types with `DecEq`".

Both should say "a proof of any proposition", as the entries changed by the
branch do. `docs/syntax.md` line 1038's mention of `DecEq.uniqueEq` is about
the lemma itself and is still right.

### 4. Dead condition in `derive_ext.rs` (read)

`derive_ext` keeps `Ok(plan) if plan.deciders.iter().all(|x| !x)`. With
`compare == false`, `field_plan_for` now sets `deciders` only inside `if
compare`, so the guard is always true. It used to drop a record whose
proof was an equation over a type parameter; that case is now wanted
(`Listed.ext` in the new example). Harmless; remove it or it will mislead
the next reader.

### 5. The refusals that are left (run)

`SW-7726-refusals.sw.txt`:

- `type Twice = { n: Nat, p: 1 ≤ n, q: p = p }`: "`==` isn't derived for
  `Twice`: the type of its field `q` mentions an earlier proof field, which
  `==` isn't derived for yet", then "an instance ... can be declared in
  `Main`". Right for an ordinary record. It could name `p`; small.
- A data field depending on an earlier field (`first: List.Member Nat
  items`): "the type of its field `first` depends on an earlier field".
  Right, unchanged.
- A data field with no `==` (the branch's `eqeq-checked-field-data`
  example): names the data field, not the proof. Right.
- `Twice.ext`: "`Twice` has no `ext`", with no reason. Unchanged by the
  branch, but now that nearly every record has one, the rare record
  without it would be helped by the reason `==` gets. Worth a ticket, not
  this merge.
- An indexed family with a proof field: "has indices", unchanged.

## What I attacked and found sound

**A field wrongly planned as a proof (question 1a).** The plan calls a field
a proof exactly when the kernel's constructor record says it is erased and
its sort is `Prop` (`ctor.field_erased[i]`, `ctor.field_sorts[i]`); the
branch didn't change that test, only removed the further demand that the
proposition be an equation. And the instance is a `DecEq`: its `yes` and
`no` carry proofs the kernel checks, so a wrong plan can't produce an `==`
that lies, only a generated term that's refused. Probed
(`SW-7726-shapes.sw.txt`, `-shapes2.sw.txt`, all accepted on the branch):

- a `Prop` parameter (`type Holding (p: Prop) = { n: Nat, h: p }`): the
  field is a proof, and is one;
- `Unit` as a field: in Stitchwort `Unit` is a proposition (the base
  compiler already called it "a proof of something other than an
  equation"), so it's left out, correctly;
- a type variable instantiated to a proposition can't be written:
  `Box (1 ≤ 2)` for `type Box (a: Type)` is `E-UNIVERSE`;
- a field that is a type (`t: Type`) is `E-UNIVERSE` at the declaration
  before derivation is asked; the plan's "is a type" branch stays for
  whatever can reach it;
- proofs between data fields, a universally quantified proof, an
  existential, a negation, a disjunction, a proof with an `if` in its
  statement, a proof about an implicit data field, a parameter that is
  itself a proof, a type with its own `[auto ord: Ord k]` parameter and a
  proof over `Map k Nat`.

**Derived before, not now (1b).** The removed code only refused; nothing
was added that refuses. Every type in the two shape probes that derived on
the base compiler derives on the branch.

**Runners (1b).** `SW-7726-runners.sw.txt` sorts, de-duplicates and compares
lists of `Weight`, a three-constructor `Shape` with proofs, `Tree` with a
proof about itself, and `Phantom (Nat → Nat)`. Output is identical, byte for
byte, on native code (default), `--machine`, `--reference` and `--js`:

```
[{ grams = 250 }, { grams = 9000 }, { grams = 9000 }] [{ grams = 9000 }, { grams = 250 }] [False, True, False]
[Circle 1, Circle 3, Rect 1 5, Rect 2 1, Dot] [False, True, False, False, False] [False, False, True, False, True]
[Tip, Node 0 [Node 9 []], Node 1 [], Node 1 [Tip]] [False, False, True, False]
[1, 2] [[True, False], [False, True]]
```

**Size (1c).** Generated in the scratch folder, not kept: a record of 40
data fields each followed by a proof (a conjunction with a `∀` in it), with
`==`, `<` and `Huge.ext` used, plus a 30-constructor type with a
disjunction proof in each: checked in about 40 s at 750 MB, on a machine at
load 150 to 200. The same 40+40 record with equation proofs took 26 s on
the branch and 42 s on the base compiler (one run each, noisy), so the
branch is no slower and its term is smaller: the old chain of one `J` per
proof field is gone. The same record with no proofs takes 1 s, so proof
fields are where the time goes, before and after; that is an existing cost,
not this branch's. Also accepted: a proof over `Nat.pow 2 4096` and
`Nat.pow 3 2000 = Nat.pow 3 2000` (nothing is evaluated: the base case
compares variables), a mutual pair with proofs in both types, the new
example's recursive and nested cases. A proof about a recursive field
can't be declared (`E-POSITIVITY`), and an indexed family is still
refused.

**The lost `[auto decEq: DecEq a]` (question 2).** A derived instance's name
is `T.%instDecEq`, which source can't write (`Weight.%instDecEq` is
`E-PARSE`), so no hand-written code passes that argument; only generated
code and instance search do, and both follow the new plan (the branch's
`nested-data-proof-field-param` and `Phantom`/`Listed` cases, and `Two`
in my probe: one parameter in data only, one in a proof only). The effect
for users is only that `==` is now found at instantiations where it
wasn't (`Phantom (Nat → Nat)`).

## Tests against claims (question 6)

- The two deleted reject examples are covered: `Shifted` (an equation
  between functions) and `Sorted` (`Ascending items`) are both in
  `examples/accept/eqeq-checked-field.sw`. `Sorted` has tests of `==` and
  `≠`; `Shifted` only has `def sameShift`, which shows the instance exists
  but runs nothing. Enough.
- Each claim in the changed docs has a case: conjunction (`Weight`), a
  record holding one (`Parcel`), `T.ext` (`sameGrams`, `allFacts`,
  `listedExt`), order, `Show`, a parameter used only in a proof, a proof
  about the type itself, containers, and the two remaining refusals as
  reject examples; the guide's snippet is in `docs/guide/examples/data.sw`.
- Not covered by a committed test, though they pass in my probes: a mutual
  group with proof fields; a `Prop` parameter; several constructors each
  with a different proof (`Tree` has one constructor with a proof); the
  runners agreeing (I don't know which runners the accept examples run
  on). Cheap to add from `SW-7726-shapes.sw.txt` if wanted.
- No test says a hand-written `T.ext` in the type's module still wins for
  a type with a non-equation proof; `examples/accept/record-ext.sw` covers
  the mechanism, and my `Grade` probe the case.

## Not checked

- No test suites, no hash snapshots, no `aoc/`, `games/rogue` or
  `tools/fmt` check: those three were grepped only.
- The branch against today's main: it is based on 2c886a3d60, and main has
  had JSON and HTTP merges since; types added there derive under the new
  rule for the first time at the merge.
- Load time of std with the dozen more eager instances.
- The language server's and `stitchwort doc`'s display of the new
  generated members.
- I read the plan and `fields_equal`; I did not read the rest of the
  generated-source builders (`derive_ord.rs` beyond its uses of
  `Field::Proof`), relying on the kernel and the probes for those.
