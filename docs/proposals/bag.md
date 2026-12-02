# A std `Bag`: counts with one representation (SW-5501)

**Status:** proposed, 2 December 2026: D3862-D3865 for Matt. A paper lane: nothing in
the tree changed. Asked by the AoC 2018 session for Matt.

How claims are marked: **[checked]** read in the code at the place given;
**[measured]** run today with the main checkout's release CLI on a scratch project;
**[cited]** from a page fetched today, linked; **[inferred]** reasoning, not run;
**[estimated]** a number I expect.

## 1. In plain words

**The problem.** A program that counts things keeps a `Map k Nat`, and such a map
has two ways to say "none of x": no entry for `x`, or `x ↦ 0`. Nothing stops the
second. AoC 2026 day 2 part 2 (being drafted; only part 1 is in the tree) keeps the
unused instructions as `type Bag = Map Color Nat`, built with `Map.counts`, and takes
one with an `alter` that removes the entry at zero. A slip such as `adjust color (n
=> n - 1)` type-checks and leaves `color ↦ 0` behind, and then the map is wrong
everywhere at once: drained this way, `Map.counts [7]` is not `Map.empty`, its
`isEmpty` is `False`, its `size` is 1 and its `maxKeyBy` still returns `Some 7`
[measured]. 2021 day 14 already works around the same doubt: its `spread` filters
out counts of 0 "to save the proofs from showing that" none occur [checked,
`aoc/src/Aoc/Year2021/Day14/Day14.sw:107`].

**The change.** A std type `Bag k` (a multiset: items with how many of each), a
record holding the map of counts and a proof that every count in it is at least 1,
built and changed only through its own operations: `xs.toBag`, `bag.count x` (0
when absent), `add`, `take`, `size`, `mostCommon`, `toList`, and their lemmas.

**What it should do.** One representation per bag, so two bags with the same count
for every item are equal (`Bag.ext`), `==` and `isEmpty` mean what they say, and a
loop that takes one item at a time ends by `decreasing bag.size` with a ready-made
lemma. Day 2's slip becomes impossible to write: a bag can't hold a 0. The proof
costs nothing at run time (it is erased, as `Mod`'s is).

## 2. What exists today

**`Set`** (`std/Set/Set.sw:11`) [checked]: `type Set k [auto ord] = { items: Map k
() }`, a record so that dot calls find `Set`'s functions. It needs no invariant: a
`Map k ()` has exactly one representation per set, so the record's fields can be
public and anyone may build `{ items = m }`. Instances are written by hand:
`Set.decEq` compares `toList`s and lifts with `Set.toListInjective`, `Set.instOrd`
is the list order, `Set.instShow` prints `Set.fromList [1, 2]`.

**`Map`** (`std/Map/Map.sw:23`) [checked]: a record around `Quot (Map.Raw k v)
Map.Raw.Equiv`, so maps with the same entries are equal for any value type
(`Map.ext`, `Map.eqIffToListEq`). That is equality of *entries*: `7 ↦ 0` is an
entry, so a map of counts is not determined by its counts.

**`Mod`** (`std/Mod/Mod.sw:14`) [checked] is the std precedent for a record with a
proof field: `{ value: Nat, isLt: value < Mod.size n }`, with a hand-written
`Mod.ext` (equal values give equal records), `Mod.instDecEq` and `Ord.byKey
Mod.value Mod.ext`. `NonEmptyList` (`{ head, tail }`) is the other way to keep an
invariant: by construction, with no proof at all.

**Records can't hide a constructor.** Stitchwort has no private fields or
constructors [checked: `docs/syntax.md` has none], so Set's pattern (an open record,
the invariant kept by convention) would let `{ counts = Map.fromList [(1, 0)] }`
in. Only a proof field, or an encoding with no bad values, keeps a bag honest.

**Proof irrelevance.** Any two proofs of one proposition are equal in conversion
(`docs/core.md`, rule I) [checked], so bags with equal maps are equal: I proved
`Bag.sameCounts (same: a.counts = b.counts): a = b` in a scratch project with one
`Eq.subst` and `byComputing` [measured]. A derived `==` is refused
(`E-INSTANCE-NONE`: the field "is a proof of something other than an equation")
[measured], so `Bag` writes its instances by hand, as `Set` and `Mod` do.

**`Map.counts` and counts as `Map k Nat`** [checked, by grep over `.sw` files]:

| Where | Uses |
|---|---|
| std | `Map.counts` (`Map.sw:235`, a fold of `insertWith x 1 Nat.add`) and 8 lemmas (`getOrCounts`, `countsPositive`, `countsGet`, `countsPresent`, `countsAbsent`, `memCountsValues`, `sumByCounts`, two fold helpers); nothing else in std counts with a map |
| aoc | `Map.counts` in 18 files (10 program files, 7 proof files, 1 test): 2018 days 2, 3, 4, 6; 2021 day 5; 2024 days 1, 11; 2025 day 8; 2026 day 1; `Aoc.Common.Life`. Count maps built by hand: 2024 day 11 (`addStones`, `insertWith stone count Nat.add`) and 2021 day 14 (`PairCounts`). Other `Map k Nat`s are distances (2024 days 16, 18, 20), prices (2024 day 22), labels or memory |
| games/rogue, tools/fmt | none |

The proofs lean on the invariant a `Bag` would carry: `countsPositive` is used in
2018 day 4 (both parts), 2025 day 8 and 2026 day 1; `countsGet`/`countsPresent` in
the same files.

## 3. What other systems do [cited, fetched 2 December 2026]

- **Python `collections.Counter`**
  ([docs](https://docs.python.org/3/library/collections.html#collections.Counter)):
  a missing item counts 0, but "counts are allowed to be any integer value
  including zero or negative counts", and "setting a count to zero does not remove
  an element ... use `del`". Since 3.10 equality treats "missing elements as having
  zero counts", so `Counter(a=1) == Counter(a=1, b=0)`; before, they differed. The
  multiset operators `+ - & |` "exclude results with counts of zero or below",
  `subtract` doesn't, and `elements()` ignores counts below one. Python lived with
  both representations and patched equality afterwards: the problem in §1.
- **Haskell `multiset`** ([`Data.MultiSet` source](https://hackage.haskell.org/package/multiset/docs/src/Data.MultiSet.html)):
  `newtype MultiSet a = MS { unMS :: Map a Occur }`, "invariant: all values in the
  map are >= 1", kept by the module's functions (the documented API shows no `MS`; `fromOccurList` requires positive
  counts and doesn't check). `delete` on an absent item changes nothing; a count
  that would reach 0 removes the key. `occur` is 0 when absent; `size` sums the
  counts, `distinctSize` counts keys; `union` adds counts, `maxUnion` takes the
  larger, `intersection` the smaller, `difference` subtracts and drops zeros.

- **Guava `Multiset`** ([javadoc](https://guava.dev/releases/snapshot-jre/api/docs/com/google/common/collect/Multiset.html)):
  `count` is "possibly zero but never negative"; `remove(e, n)` with fewer present
  removes them all; `size()` is the total of all occurrences, not the distinct
  count; equal when "the same elements with the same counts"; a negative count is
  an `IllegalArgumentException`.
- **Lean/Mathlib `Multiset`** ([Defs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Multiset/Defs.html),
  [AddSub](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Multiset/AddSub.html),
  [Count](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Multiset/Count.html)):
  "the quotient of `List α` by list permutation", so it has one representation by
  construction; `card` is the length; `erase_of_notMem: a ∉ s → s.erase a = s`;
  `card_erase_lt_of_mem: a ∈ s → (s.erase a).card < s.card`; `s - t` is truncated
  subtraction of counts; `+` adds counts, `∪` takes the larger, `∩` the smaller;
  `Multiset.ext: s = t ↔ ∀ a, count a s = count a t`. Mathlib's `Finsupp`
  ([Defs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finsupp/Defs.html))
  is the record-with-proof shape this note proposes: `support`, `toFun` and
  `mem_support_toFun: a ∈ support ↔ toFun a ≠ 0`, and it notes `Multiset α ≃+ α →₀
  ℕ`.

So every typed library keeps one representation (Haskell and Guava through their APIs,
Mathlib by quotient or proof field); an absent item counts 0 everywhere; taking an
absent item changes nothing in all three that define it; `size` is the total.

## 4. The questions in the ticket

**Representation.** Four candidates:

- (a) *Record with a proof field*: `type Bag k [auto ord: Ord k] = { counts: Map k
  Nat, positive: ∀ (x: k) (n: Nat) => counts.get x = Some n → 0 < n }`. The map is
  plain, so `bag.counts` reads with every `Map` function and lemma, and a program
  can still say `bag.counts.values`. Each operation proves positivity once, in std.
  Equality is equality of maps (rule I, measured above).
- (b) *Set's pattern*, an open record `{ counts: Map k Nat }`: no proofs, but no
  guarantee either, since nothing hides the constructor. That is today's problem
  with a new name.
- (c) *By construction*, store `n - 1` (as `NonEmptyList` stores a head): no proof
  and no bad values, but the map you can see is off by one, so `bag.counts` can't
  be offered and every lemma carries a `+ 1`.
- (d) *Mathlib's quotient of lists*: one representation, but `count` is O(n) and
  `Map`'s tree and lemmas are lost.

I recommend (a). It is the sketch in the ticket and Mathlib's `Finsupp`; `Mod`
shows the std pattern for its instances. The field is named `counts`, so a
program reads `bag.count x` for one item and `bag.counts` for the map.

**Building it.** `Bag.fromList xs` and `xs.toBag`, by analogy with `Set.fromList`
and `xs.toSet` (the `L-TO-SET` lint already prefers the dot form), rather than the
ticket's `Bag.of`. `Bag.empty`, `Bag.singleton x`.

**`take` on an absent item.** Options: the same bag (Mathlib's `erase`, Haskell's
`delete`, Guava's `remove`), or `Option (Bag k)`. I recommend the same bag: then
`(bag.take x).count x = bag.count x - 1` holds with no case split (truncated
subtraction), and a loop that needs to know takes from `mostCommon`, which only
returns a present item. If a search ever wants "take or fail", `Set.insertNew`'s
shape (`takeNew: Option`) is the precedent; nothing in the repo needs it today.

**Which operations.** Driven by the repo's uses (§2) and the precedents:

| Operation | Meaning |
|---|---|
| `count x` | how many `x`, 0 when absent |
| `x ∈ bag` / `contains` | `0 < count x` |
| `add x`, `addCount x n` | one more `x`; `n` more (2024 day 11 and 2021 day 14 add a multiplicity) |
| `take x` | one fewer `x`, the same bag when absent |
| `size` | the total, `bag.toList.length` (as `Set.size` is its `toList`'s length; O(distinct) [inferred]) |
| `isEmpty` | `size = 0`, which is also "no entries" |
| `toList` | the items in order, each repeated by its count |
| `toSet` | the distinct items (its `size` is the distinct count) |
| `mostCommon` | `Option k`: the largest count, ties to the smallest item, as `Map.maxKeyBy` (Python's `most_common`) |
| `foldLeft`, `mapItems` (counts of equal images added) | for 2024 day 11's blink and 2021 day 14's step |

Two-bag operations (`addAll` adding counts, `union` the larger, `intersect` the
smaller, `difference` truncated) have no user in the repo; I recommend fixing
their names and meanings now (Mathlib's and Python's: `union` is the larger, so
`(a.union b).toSet = a.toSet.union b.toSet` and a bag of ones behaves as a set)
and adding each with the first program that needs it.

**Lemmas**, proved once in std: `countFromList` (`xs.toBag.count x = xs.count (==
x)`), `countAdd`/`countAddOther`, `countTake`/`countTakeOther`, `sizeAdd` (`+ 1`),
`sizeFromList` (`= xs.length`), `sizeTakeLess (present: 0 < bag.count x):
(bag.take x).size < bag.size`, `mostCommonPresent`/`mostCommonNone` (`None`
exactly for the empty bag) and `mostCommonMax`, `ext` (equal counts give equal
bags: true only because there is one representation), `toListPerm`
(`List.Perm xs.toBag.toList xs`, the std `List.Perm` of
`std/List/Toolkit.sw:563`), `memReads` (`x ∈ bag` reads as `0 < bag.count x`).

**What happens to `Map.counts`.** Options: keep it beside `Bag`; keep it as
`xs.toBag.counts`; or remove it and sweep its 18 files to `xs.toBag`. I recommend
removing it. Two ways to count a list is the problem this note solves, and most
uses read as well or better on a bag: `Map.counts |> .maxKeysBy (_ c => c)`
becomes `.toBag.counts.maxKeysBy …` or `.mostCommon`, `.getOr x 0` becomes
`.count x`, and the proofs' `countsPositive` becomes the field `bag.positive`. Its
8 lemmas become `Bag`'s. The migration doesn't count (D2303).

**Derived `Eq`, `Ord`, `Show`.** Not derivable (measured), so hand-written, as for
`Mod` and `Set`: `==` compares the count maps (`Map.decEq`, lifted by
`sameCounts`); `Ord` is `Ord.byKey Bag.counts Bag.sameCounts`; `Show` prints
`Bag.fromList [1, 1, 2]`, its `toList`, so the output is valid source and shows the
repeats. Equality means the same count for every item, which is also "the lists
are permutations" (`toListPerm`). A side finding: the `E-INSTANCE-NONE` note says
two such records "equal in their data can still differ" in the proof field, which
rule I makes untrue; the note should say the proof's type depends on the data.

**A decreasing loop** reads (day 2 part 2's rule isn't in the tree, so this shows
the shape, not its puzzle):

```
def tour (unused: Bag Color) (here: Color): Nat
    decreasing unused.size
:=
  match next: unused.mostCommon with
    | None => 0
    | Some color =>
      distanceTo here color
        + tour (unused.take color) color [decreasing := unused.sizeTakeMostCommon next]
```

with `Bag.sizeTakeMostCommon (h: bag.mostCommon = Some x): (bag.take x).size <
bag.size` given by std (`mostCommonPresent` then `sizeTakeLess`).

## 5. Costs

- **Run time**: none for the proof (erased, `docs/core.md`, "Running"); `size` is
  a fold over the distinct items, O(d), against today's `values.sum` [inferred].
  Caching the total in the record (a `total` field with an equation tying it to
  the counts) would make it O(1) and can wait for a profile showing it.
- **std**: a new `std/Bag/Bag.sw` and `Spec.sw`, about 15 definitions and 20
  lemmas; each changing operation proves positivity from `Map.getInsertWith` or
  `Map.getAlter`, a few lines each [estimated, from `Map.countsFoldPositive`'s 25
  lines covering a whole fold]. Full API docs, tests, a guide paragraph
  (`docs/guide/06-namespaces-and-library.md`) and `docs/syntax.md`'s library list.
- **Sweep**: 18 files using `Map.counts` and 2 hand-made count maps; 7 proof files
  change their lemma names; their hashes change (D2303).
- **Formatter**: no syntax, so neither formatter changes [inferred].
- **Lanes** [estimated from past std-type lanes' actuals]: one Opus or Sonnet std
  lane of about an hour for `Bag` and its lemmas, then a Sonnet sweep of about 45
  minutes for `aoc/`; day 2 part 2 can use `Bag` as soon as the first merges.

## 6. Recommendation

Add `Bag k` to std as a record over `Map k Nat` with a proof that every stored
count is positive, built by `xs.toBag`, with the operations and lemmas of §4; `take`
on an absent item leaves the bag as it is; hand-written `==`, order and `Show`;
`Map.counts` removed and its uses swept to bags; two-bag operations named now and
added on first use.

## 7. Questions for Matt

**D3862. Add a std `Bag` (multiset) that can't hold a count of 0?** [rec: yes]

- *The problem.* Counts kept in a `Map k Nat` can say "none of x" two ways, and a
  slip that leaves `x ↦ 0` type-checks and breaks `==`, `isEmpty`, `size` and
  `maxKeyBy` together [measured].
- *The change.* `Bag k`: the map of counts plus a proof, checked by the compiler
  and free at run time, that every count is at least 1; `count`, `add`, `take`,
  `size`, `mostCommon`, `toList` and their lemmas, proved once in std.
- *What it should do.* Day 2's bag can't go wrong that way; bags with the same
  counts are equal; a take-one-at-a-time loop ends by `decreasing bag.size` with a
  std lemma. About an hour's lane [estimated].

**D3863. Taking an item the bag doesn't have leaves it unchanged?** [rec: yes]

- *The problem.* `bag.take x` with no `x` must do something: nothing, or return
  `Option` and make every caller handle `None`.
- *The change.* It returns the same bag, as Mathlib, Haskell and Guava do; loops
  take an item `mostCommon` found, and the lemma says how the count drops.
- *What it should do.* `take` stays a plain function; one lemma, `count` drops by
  one or stays 0, covers both cases.

**D3864. Replace `Map.counts` with `xs.toBag` everywhere?** [rec: yes]

- *The problem.* With both, a program has two ways to count a list, and the map
  one is the one that allows zeros.
- *The change.* `Map.counts` and its 8 lemmas go; 18 AoC files (10 programs, a test, 7
  proof files) and 2 hand-made count maps move to `Bag`, whose `.counts` still
  gives the map for reading.
- *What it should do.* One way to count; the AoC proofs use `bag.positive`
  instead of `Map.countsPositive`; their hashes change (D2303).

**D3865. Add two-bag operations only when a program needs them, with Mathlib's
meanings?** [rec: yes]

- *The problem.* Libraries disagree on what "union" of bags means (Haskell adds
  counts; Python and Mathlib take the larger), and nothing in the repo combines
  two bags yet.
- *The change.* Fix the names now: `addAll` adds counts, `union` takes the larger,
  `intersect` the smaller, `difference` subtracts down to 0; write each with its
  first user.
- *What it should do.* `union` agrees with `Set.union` on a bag's items, and std
  doesn't carry unused definitions and proofs.
