# Effectful callbacks for `Map` and `Set` (SW-7208)

**Status:** design note, 18 December 2026, paper lane on Opus. Nothing is
built. Questions for Matt are in §6.

Claims are marked **[source]** (read at `424a0dbb4d`), **[measured]** (probes
run with the main checkout's release binary on scratch files, quoted in §7)
or **[cited]** (other systems, sources in §8).

## 1. The problem

Since SW-2002, the callbacks of `List`'s and `Array`'s `map`, `filter`,
folds, `any`, `all`, `count` and `sumBy` may perform abilities, so
`lines.map Range.read` stops at the first bad line with its message.
`Map` and `Set` got this only for the functions written through `toList`
(`Map.find`, `Set.find`, `Set.findMap`, `Set.flatMap`). Their `map`,
`mapWithKey`, `filter`, `filterMap`, `partition`, `foldLeft`, `any`, `all`,
`count` and `sumBy` still take pure callbacks **[source]**, so a program that
wants to check or parse every value of a map has to convert it to a list
first and back again:

    -- today
    let checked := m.toList.map ((key, text) => (key, Range.read text))
    checked.toMap
    -- wanted
    m.map Range.read

Why they were left: each is `Quot.lift` of a tree walk over `Map.Raw`
(`std/Map/Map.sw`, `std/Map/Raw.sw`), and a lift needs a proof that the walk
gives the same result for two trees holding the same entries (the
`…Respects` lemmas in `std/Map/Spec.sw`). Those proofs exist only for pure
walks.

## 2. What the kernel actually requires

Two findings change the shape of the question.

**A lift into a computation is already allowed; no kernel change is
needed.** `Quot.lift f h q` takes `f: A → B` for any `B: Type` and `h`
saying related inputs give equal results (`docs/core.md`, Quotients)
**[source]**. A computation `{e} B` is the ordinary type `CompIn e B`: a
plain value in the empty row, otherwise a `Comp` tree, which is data
(`docs/core.md`, Abilities) **[source]**. So `Quot.lift` into `{e} B` is
sound as it stands; the proof obligation is that two equivalent trees give
*the same computation*: the same operations in the same order, with the same
continuations. An in-order walk does: two equivalent raw maps have the same
`toList`, so they visit the same entries in the same order. An
"effect-aware `Quot.lift`" (option (b) in the ticket) is not a kernel
feature at all. What is missing is (i) an elaborator gap and (ii) proofs:

- (i) In computation mode the elaborator reads `Quot.lift …` (result type a
  bare type variable) as a pure value and wants `B` to be `Nat`, not
  `{e} Nat`: `E-TYPE-MISMATCH`, even with `[b := Effect.CompIn e Nat]`
  written out **[measured, probe A]**. Lifting a thunk, `() → {e} B`, and
  calling it gets round this, and checks and computes correctly
  **[measured, probe B]**.
- (ii) The respects lemmas must hold for every row `e`, not just the empty
  one. Std has no effect-generic list lemmas at all today: every `List`
  lemma is about the pure case (`std/List/Toolkit.sw` header) **[source]**,
  and the monad laws `bindAssoc`/`bindDone` are stated for `Comp`, not for
  `CompIn e` (`std/Effect/Laws.sw`) **[source]**.

**A std definition can choose its body by the row.** Std may name the
constructors of `Effects` (`docs/core.md`, Rows) **[source]**. A definition
written `match e with | Empty => pureBody | Ops op res => effectfulBody`
checks, its pure use is the pure body by computation (`byComputing` proves
`splitSum xs f = pureSum xs f` for every pure `f`), and the effectful use
fails at the first bad element. All three runners agree **[measured,
probe C]**. At run time the empty-row specialiser already replaces "a
`case` on [a row parameter] by its `Empty` branch" (`crates/rt/src/
specialise.rs`, header, step 1) **[source]**, so a pure call runs exactly
today's tree walk.

## 3. Options

### (a) Redefine every one of them through `toList`

`Map.foldLeft m z f := m.toList.foldLeft z (acc e => f acc e.fst e.snd)`,
`Map.map m f := m.toList.map (…) |> Map.fromListFast`, and so on.

- *Proofs:* every pure lemma about these functions loses the definition it
  was proved from. About 110 theorems in `Map/Map.sw`, `Map/Spec.sw` and
  `Set/Spec.sw` mention them (counted by declaration, a rough upper bound)
  **[source]**; the `…ToList` and `…Respects` lemmas become trivial, but
  `getMap`, `getMapWithKey`, `getFilter`, `sizeFilter`, `toListFilter` and
  the like have to be re-proved through `fromListFast` of a sorted list.
  Several hours of proof work, and churn in the most-used container.
- *Run time:* every pure call pays for building the entry list (O(n)
  allocation), `any`/`all` read the whole map before stopping, and `map`
  rebuilds the tree instead of keeping its shape. Pure is the common case.
- *Users:* the same as (c).

Not recommended: it makes the common case slower to make the rare case
possible.

### (b) Generalise the tree walks to every row (lift a thunk)

Write `Map.Tree.foldLeft`, `any`, `all` with effectful callbacks, as `List`'s
are, and lift them through the thunk of §2. The pure case reduces to
today's walk, so pure lemmas keep their statements and, as with `List` and
`Array` in SW-2002, nearly all their proofs.

- *Proofs:* new and real work for the folds: `bindIn`'s laws for any row
  (by cases on the row, from `Effect/Laws.sw`), the append laws for
  effectful `List.foldLeft`/`any`/`all` (e.g. `any (xs ++ ys)` is "`any xs`,
  then `any ys` if that was false"), and `Tree.foldLeftOnto`, `anyOnto`,
  `allOnto` generalised: about 9 new lemmas, by induction with the monad
  laws. These use `Quot.sound` via function extensionality, as `Map`
  already does, so `stitchwort axioms` doesn't change for any `Map` user.
- *Builders are harder.* `Map.Raw.map` is a record holding the new tree
  *and* proofs that it is ordered, sized and balanced **[source]**. An
  effectful map produces its tree inside a computation, so those proofs
  have to be carried through it (`Effect.bindAlwaysIn` with an "every result
  has this shape" fact), and the respects lemma becomes "two computations
  with equivalent results give equal quotients": a new generic lemma about
  `Comp`. Doable, but Opus work with an uncertain size.
- *Run time:* the best: the tree walk itself, short-circuiting from the
  first entry, no list.
- *Elaborator:* the thunk is a workaround for gap (i); a std helper
  `Quot.liftIn` could hide it, or the elaborator could learn that a call
  whose result type is a computation is one (a separate ticket).

### (c) Choose by the row: today's tree walk when pure, `toList` when effectful (recommended)

Each function gets an effectful signature and a two-armed body:

    def Map.foldLeft (m: Map k v [ord := o]) (initial: b) (f: b → k → v → {e} b): {e} b :=
      match e with
        | Empty => Quot.lift (Map.Raw.foldLeft f initial) (…today's proof…) m.raw
        | Ops op res => Map.foldLeftList [e := Ops op res] m initial f

where `Map.foldLeftList` (a std-internal helper, perhaps not even named
publicly) is `m.toList.foldLeft initial (acc e => f acc e.fst e.snd)`, and
the builders' effectful arm is `m.toList.map …` / `filter` / `filterMap`
followed by `Map.Raw.fromListFast`, which is O(n) on ascending keys
(`std/Map/Spec.sw:2068`) **[source]**.

- *Proofs:* none needed. The effectful arm is built from `toList`, which
  is already lifted, and from `List`'s effectful functions and `fromList`,
  so there is no new `Quot.lift` and no new respects lemma. The pure arm is
  today's body, so every existing lemma keeps its statement and, since its
  `Map.foldLeft …` unfolds to that arm by computation at the empty row
  (probe C's `pureCase`), its proof, barring proofs that unfold a definition
  syntactically; the SW-2002 lanes saw none of those for `List` and
  `Array`. Optionally (stage 3) the `…ToList` lemmas can be restated for
  every row, by cases on `e`: the `Ops` arm is true by definition, the
  `Empty` arm is the existing lemma. That gives users one statement,
  "`m.foldLeft z f` is `m.toList.foldLeft …`", whatever `f` performs.
- *Run time:* pure calls run exactly today's code (the specialiser takes
  the `Empty` arm). Effectful calls pay O(n) for `toList` before the first
  callback, and `map`/`filter` rebuild in O(n); since the callbacks already
  cost O(n) calls, and effectful code is the rarer path, this is a constant
  factor (estimated 2 to 3× for `map` over a pure-tree map; not measured).
  `any`/`all` still stop *calling* the callback at the first decided entry,
  as `List.any` does; they just built the list first.
- *Semantics:* effects run in ascending key order, the callback is called
  at most once per entry, and `any`/`all` stop once decided, the same
  promises the `List` toolkit makes (its header) **[source]**. Well-defined
  because `Map`'s quotient identifies trees by their sorted entry list: key
  order is part of the value, unlike a multiset, where Mathlib's
  `Multiset.traverse` has to demand a commutative applicative **[cited]**.
- *Cost of the two arms:* the two arms aren't proved to agree; they can't
  disagree on anything observable, since for a pure callback only the
  `Empty` arm is ever used, and for an effectful one only the `Ops` arm. The
  optional row-generic `…ToList` lemmas of stage 3 pin the `Ops` arm down
  in terms users understand.
- *Precedent:* this is the first std definition outside `core/Effect.sw`
  to branch on a row (§6, D4107). Design C already computes differently
  at the empty row by design (`docs/core.md`, Rows); this uses it
  deliberately.
- *Elaborator friction:* the `Ops` arm must pass its row explicitly,
  `[e := Ops op res]`, or the call's row defaults to empty
  (`E-TYPE-MISMATCH`, "the row of this call was set to the empty row")
  **[measured, probe C]**. Worth a small ticket: a row unknown compared with
  `Comp op res B` for abstract `op` should be solved to `Ops op res`.
  *Fixed (SW-7252):* the arm's `Comp op res B` is now taken as code in the
  row `Ops op res`, so effectful calls there are sequenced and calls need no
  `[e := …]` (`docs/core.md`, Computation mode).

### (d) A `traverse` primitive on `Map.Raw`

A single shape-keeping `Map.Tree.traverseWithKey: (k → v → {e} w) → Tree k v
→ {e} Tree k w`, as Haskell's `containers` has (`traverseWithKey`, "traverses
in order of increasing key") **[cited]**, from which `map`/`mapWithKey`
derive. It runs fastest (no list, keeps the shape) but carries all of (b)'s
builder proof problem: the result tree's ordered/sized/balanced proofs
live behind the computation. It is (b) for builders, not a third route.

### What other libraries do

- **Haskell `containers`** (no proofs): `Data.Map` has
  `traverseWithKey :: Applicative t => (k -> a -> t b) -> Map k a -> t (Map k b)`,
  `traverseMaybeWithKey`, and `Foldable`/`Traversable` instances that fold
  and traverse "in order of increasing key" **[cited]**: any applicative, key
  order, shape kept.
- **Lean 4 `Std.TreeMap`** (a structure with a well-formedness proof, not a
  quotient): `foldlM`, `foldrM`, `forM` and `forIn` in any monad, ascending
  order; no `mapM`, `filterMapM`, `anyM` or `allM`; `any`/`all` are pure
  **[cited]**. So Lean offers effectful folds and loops, not effectful
  builders.
- **Mathlib `Multiset.traverse`** lifts list traversal through the quotient,
  `Quotient.lift (Functor.map Multiset.ofList ∘ traverse f) ⋯`, and requires
  `[CommApplicative F]` **[cited]**, because a multiset has no order an
  effect could follow (my reading; the page doesn't say why). It is the
  same construction as (c)'s effectful arm, through the list.

## 4. Recommendation

**(c)**: give every one of these functions an effectful callback, with
today's tree walk as the body at the empty row and a `toList`-based body
otherwise. It needs no kernel change, no new proofs for the change itself,
keeps pure code's speed and every existing lemma, and gives users
`m.map Range.read`, `m.all (key value => …)` with `Fail`, `set.count …` with
`Log`, and so on, with `List`'s guarantees (key order, once per entry,
`any`/`all` stop when decided). Take (b) later, function by function, only
if a profile shows the effectful path's list costs matter.

**The problem.** `Map`'s and `Set`'s `map`, `filter`, folds, `any`, `all`,
`count` and `sumBy` only take pure callbacks, so checking every value of a
map means converting it to a list and back.

**The change.** Each gets an effectful callback. When the callback is pure,
it runs exactly today's code, with today's proofs; when it performs
something, it walks the map's entries as a list in key order.

**What it should do.** `m.map Range.read` stops at the first bad value with
its message; pure code is unchanged in speed (same code at run time,
**[source]**: the specialiser picks the pure body) and in proofs (no
existing lemma restated, estimated). Effectful calls cost an extra O(n) list
(estimated 2 to 3× a pure call for `map`, not measured).

## 5. Stages

Times are agent time, from SW-2002's two stages (about 10 minutes each,
mostly signature changes and snapshot re-recording).

1. **Map** (Sonnet, about 20 min): `Map.foldLeft`, `any`, `all`, `map`,
   `mapWithKey`, `filter`, `filterMap` take `{e}` callbacks and branch on the
   row as in §3(c); `partition`, `count`, `sumBy`, `foldRight` follow
   (`count` is already `toList`-based, so it only changes its signature).
   Doc comments say what `List`'s say (key order, once per entry, stops when
   decided). One test per function with `Fail`, plus a pure `byComputing`
   test that the pure use is the tree walk. Check that
   `examples/accept/quot-wrapped-lift-folds.sw` and the goals snapshots
   still show folded `Map.insert`-style calls: the lift leaf is now under a
   case on the row, which reduces at the empty row, so it should, but it is
   the one place where a change to a definition's case tree is visible.
   Re-record the hash snapshots (prelude, examples) and the extraction
   snapshots (the workflow note from SW-2002, commit `d7c9adec89`: std
   changes with `{e}` check the extraction snapshots).
2. **Set** (Sonnet, about 10 min): `Set.foldLeft`, `filter`, `any`, `all`,
   `count`, `sumBy`, `map`, `partition` take `{e}` callbacks; most are one
   line over `Map`'s, so only signatures and doc comments change.
   Update `docs/guide/08-abilities.md` (its list of effectful std
   functions) and `docs/syntax.md` where they list them.
3. **Optional: row-generic `…ToList` lemmas** (Sonnet, about 20 min):
   restate `Map.foldLeftToList`, `anyToList`, `allToList`,
   `Set.foldLeftToList` etc. for every row, by cases on `e`, so users have
   one equation whatever the callback performs.
4. **Elaborator tickets, independent** (DeepSeek or Sonnet): solve a row
   unknown against `Comp op res B` with abstract `op` as `Ops op res`
   (removes the `[e := Ops op res]`); and read `Quot.lift` with a
   computation result type as a computation (removes the thunk workaround,
   needed only if (b) is ever taken).

Not staged: (b)'s generalised tree walks. If wanted later, one Opus lane for
the folds (about 9 lemmas; est. 45 min) and a separate design question for
the builders.

## 6. Decisions for Matt

- **D4106: give `Map`'s and `Set`'s `map`, `mapWithKey`, `filter`,
  `filterMap`, `partition`, `foldLeft`, `foldRight`, `any`, `all`, `count`
  and `sumBy` effectful callbacks, with `List`'s promises (effects in
  ascending key order, the callback at most once per entry, `any`/`all`
  stopping once decided)?** [rec: yes] It is user-visible: these become the
  same as `List`'s, and `foldRight`'s effects run largest key first, as
  `List.foldRight`'s run last element first.
- **D4107: build it by choosing the body by the row (option (c)): today's
  tree walk for pure callbacks, a walk over `toList` for effectful ones,
  rather than redefining everything through `toList` (a) or proving the tree
  walks correct for every effect (b)?** [rec: (c)] It is the first std code
  outside the effect core to branch on the row, which design C allows; the
  end state has two bodies per function, kept in step by sharing their
  `toList` lemma (stage 3), and leaves (b) open for any function a profile
  says is worth it.

## 7. Probes

Run on 18 December 2026 with `/Users/agent/repos/mdr/stitchwort/target/
release/stitchwort` (built 09:01 that day), against a copy of std with one
file added, `check --std --std-dir std std/Probe/Probe.sw`.

**A.** A lift into an effectful result, written directly:

    def Bag.walk (q: Quot (List Nat) Same) (f: Nat → {e} Nat): {e} Nat :=
      Quot.lift [b := Effect.CompIn e Nat] (walk f) (a b same => Eq.cong (walk f) same) q

gives `E-TYPE-MISMATCH: expected Nat, but this has type {e} Nat` (with or
without the `[b := …]`).

**B.** Lifting a thunk and calling it checks, and computes for pure and
`Fail` callbacks (`pureWalk: … = 9` and `demo1Ok: … = Ok 3` by
`byComputing`):

    def Bag.delayed (f: Nat → {e} Nat) (xs: List Nat): () → {e} Nat := () => walk f xs

    def Bag.walk (q: Quot (List Nat) Same) (f: Nat → {e} Nat): {e} Nat :=
      let run: () → {e} Nat := Quot.lift (Bag.delayed f) (a b same => Eq.cong (Bag.delayed f) same) q
      run ()

**C.** Choosing the body by the row:

    def Probe.splitSum (xs: List Nat) (f: Nat → {e} Nat): {e} Nat := match e with
      | Effect.Effects.Empty => Probe.pureSum xs f
      | Effect.Effects.Ops op res => Probe.effSum [e := Effect.Effects.Ops op res] xs f

    theorem Probe.pureCase ∀ (xs: List Nat) (f: Nat → Nat): Probe.splitSum xs f = Probe.pureSum xs f := byComputing
    theorem Probe.demo2Err: Probe.demo2 = Err "too big" := byComputing

checks (`checked 1 standard library file`). Without `[e := …]` the `Ops`
arm is `E-TYPE-MISMATCH` ("the row of this call was set to the empty row").
A program printing `splitSum [1, 2, 3] (x => x + 1)`, and `Fail.toResult`
of it with a check failing on 5 and on a passing list, prints `9`,
`Err "too big"`, `Ok 3` under `run`, `run --js` and `run --reference`.

## 8. Sources

- Haskell `containers` 0.8.1, `Data.Map.Strict`:
  https://hackage.haskell.org/package/containers-0.8.1/docs/Data-Map-Strict.html
  (signatures of `traverseWithKey`, `traverseMaybeWithKey`; instance notes
  "Traverses in order of increasing key", "Folds in order of increasing key").
- Lean 4 `Std.TreeMap`:
  https://leanprover-community.github.io/mathlib4_docs/Std/Data/TreeMap/Basic.html
  (`foldlM`, `foldrM`, `forM`, `ForIn`; `TreeMap` as a structure with a
  bundled well-formedness invariant; `any`/`all` pure).
- Mathlib `Multiset.traverse`:
  https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Multiset/Functor.html
  (`[CommApplicative F]`, defined by `Quotient.lift` of list traversal).
