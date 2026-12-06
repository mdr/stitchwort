# A std `BiMap`: a one-to-one map, both ways

**Status:** design note, 6 Dec 2026 (SW-6138, Opus paper lane). Nothing is
built. Asked for by the AoC session for AoC 2026 day 6: an injective map
held as two `Map`s, one each way, with a proof field that they agree, as
`Graph` keeps `listed` and `Bag` keeps `positive`. Builds on
[bag.md](bag.md) (D3862-D3865: a record over `Map` with an invariant field;
D3865: operations named now, written with their first user) and
[abstract-types.md](abstract-types.md) (D3867, D3868: `Bag` is abstract).
Code is as of `25784ccd9`.

Labels: **[checked]** read at the file given; **[cited]** from a page
fetched today, linked; **[estimated]** my reckoning, not measured;
**[inferred]** my reasoning.

## 0. Summary

- **The problem.** Day 6 lays lights out on a grid and needs both "which
  light is at this position" and "where is this light". Today its `Layout`
  is `Map Position LightId` plus a `Set LightId` of placed lights
  (aoc/src/Aoc/Year2026/Day06/Day06.sw:48 **[checked]**), and "where is
  this light" would be a linear search (`Map.findKey`). Nothing says the
  map and the set agree, and nothing stops a light being placed twice, so
  any proof about the layout carries that bookkeeping by hand.
- **Recommendation.** An abstract type `BiMap k v`, like `Bag`: a forward
  `Map k v`, a backward `Map v k`, and a field proving
  `forward.get k = Some v ↔ backward.get v = Some k`. Both lookups are
  O(log n). Adding a pair is **checked**: `m.insertNew key value` returns
  `None` when the key or the value is already bound, as `Set.insertNew`
  does for a set. The replacing `m.insert`, which drops the stale pair(s),
  is named now with its meaning fixed and written with its first user (the
  D3865 rule). `BiMap.fromList` returns `Option` (`None` on a repeated key
  or value).
- **Can something land at once?** Nothing worth landing before the
  answers: every piece is a user-visible std name. Day 6 works as it is
  today; if it wants "where is this light" before the type lands, std
  already has `layout.lights.findKey (position light' => light' == light)`
  with `Map.findKeySome` as its spec (§5).
- **Decisions** (§7): D?1 add the type, abstract, checked `insertNew` now
  and replacing `insert` later; D?2 the names (`BiMap`, `keyOf`,
  `inverse`, `containsValue`); D?3 `fromList` returns `Option`.

## 1. What exists

- `Map k v` (std/Map/Map.sw **[checked]**): `get`, `contains` (and
  `key ∈ m`), `insert` (replaces), `remove`, `size` (O(1)), `toList`,
  `keys`, `values`, `findKey`, and lemmas `getInsert`, `getInsertOther`,
  `getRemove`, `getRemoveOther`, `sizeInsert`, `memValues`, `ext`.
  `Map.invert : Map k v → Map v (NonEmptyList k)` (Map.sw:231) is a
  one-off snapshot, not kept up to date, and allows several keys per
  value.
- `Set.insertNew : Set k → k → Option (Set k)` (Set/Set.sw:30
  **[checked]**): `None` when the key was there, with `insertNewNone`,
  `insertNewSome`, `insertNewOfAbsent` (Set/Spec.sw:306-325). The house
  word for "add, but tell me if it was already there".
- `Bag k` (std/Bag/Bag.sw **[checked]**): `abstract type` record of
  `counts: Map k Nat` and `positive: Bag.Positive counts`; equality by
  `Bag.sameCounts` (the proof field is irrelevant), `ext`, hand-written
  `==`, `Ord`, `Show`. The template for this type.
- `x ∈ c` is hard-wired in the elaborator for `Set`, `Map`, `Bag` and
  `BiMap` (crates/elab/src/membership.rs **[checked]**): it means
  `c.contains x = True`. A new type needs a few lines there to join, as
  `Bag` did (SW-5515, DeepSeek, 21 min) and `BiMap` did (SW-6141).
- No std type takes two `[auto … Ord …]` instance parameters yet
  (grep over std, aoc, examples **[checked]**). `BiMap` needs one for
  each side; the build lane's first step is a five-line probe that such a
  type elaborates and that `m.get` finds its instances (§6).

### Other libraries **[cited]**

| Library | Checked add | Replacing add | Backward lookup |
|---|---|---|---|
| Haskell [`Data.Bimap`](https://hackage.haskell.org/package/bimap/docs/Data-Bimap.html) | `tryInsert` (unchanged if either is bound, silently) | `insert` ("any overlapping bindings are deleted") | `lookupR`, `memberR` |
| Guava [`BiMap`](https://guava.dev/releases/snapshot-jre/api/docs/com/google/common/collect/BiMap.html) | `put` (throws if the value is bound to another key) | `forcePut` | `inverse()` view |
| Rust [`bimap`](https://docs.rs/bimap/latest/bimap/btree/struct.BiBTreeMap.html) | `insert_no_overwrite` (`Err` if either is bound) | `insert` (returns what it overwrote; "can actually reduce the size") | `get_by_right`, `contains_right` |

All three offer both adds. Two of three make the plain name replace, like
their `Map`; Guava makes the plain name checked. Haskell's `fromList`
lets later pairs override.

## 2. The type

```
--| Every key bound to a value exactly when that value is bound back to the key.
def BiMap.Agree (forward: Map k v [ord := ok]) (backward: Map v k [ord := ov]): Prop :=
  ∀ (key: k) (value: v) => forward.get key = Some value ↔ backward.get value = Some key

--| A one-to-one map: each key has at most one value and each value at most one
--| key, and both lookups take O(log n).
abstract type BiMap (k: Type) (v: Type) [auto ordKey: Ord k] [auto ordValue: Ord v] = {
  forward: Map k v [ord := ordKey],
  backward: Map v k [ord := ordValue],
  agree: BiMap.Agree forward backward
}
```

- **Abstract**, like `Bag` (D3868): outside `Std.BiMap` the fields are
  hidden, so a bimap is only made by operations that keep `agree`. Readers
  that hand out the maps: `m.toMap` (the forward map) and
  `m.inverse.toMap` (the backward one).
- `agree` alone gives injectivity both ways and equal sizes, so no other
  field is needed **[inferred]**.
- Equality as `Bag.sameCounts`: two bimaps with the same forward map are
  equal (the backward map is determined by `agree` and `Map.ext`, the
  proof by irrelevance).
- The proof is erased at run time; a bimap is two trees. Memory is twice a
  `Map`'s; each change does two tree operations.

## 3. The API

Names follow `Map` where the meaning is the same, so a reader who knows
`Map` guesses right; the backward side is named for what it gives.
Complexities are for `n` pairs.

| Function | Type | Meaning |
|---|---|---|
| `BiMap.empty` | `BiMap k v` | no pairs |
| `BiMap.singleton key value` | `BiMap k v` | one pair |
| `m.get key` | `Option v` | the key's value, O(log n) |
| `m.keyOf value` | `Option k` | the value's key, O(log n) |
| `m.contains key` | `Bool` | `key ∈ m`, membership of its keys |
| `m.containsValue value` | `Bool` | also `value ∈ m.inverse` |
| `m.size`, `m.isEmpty` | `Nat`, `Bool` | O(1) |
| `m.toList` | `List (k, v)` | pairs in key order |
| `m.toMap` | `Map k v` | the forward map |
| `m.inverse` | `BiMap v k` | the same pairs turned round, O(1) (swaps the fields) |
| `m.insertNew key value` | `Option (BiMap k v)` | `None` when `key` or `value` is already bound (even to each other) |
| `m.remove key` | `BiMap k v` | without `key` and its value; the same bimap when `key` is absent |
| `BiMap.fromList pairs`, `pairs.toBiMap` | `Option (BiMap k v)` | `None` when a key or a value repeats |
| `==`, `Show` | | by the forward map; prints `BiMap.fromList [(1, "a"), …]` as `Map` and `Bag` print |
| *later:* `m.insert key value` | `BiMap k v` | replacing: drops `key`'s old pair and `value`'s old pair, then binds them (§4) |

Removing by value is `m.inverse.remove value |> .inverse`; a
`removeValue` waits for a user. `Ord`, `map`, `filter` and `union` wait
too (D3865's rule).

### 3.1 Spec lemmas

Statements as they would be written (`contains … = True` is what
`key ∈ m` elaborates to, so they read as `∈`).

Agreement and injectivity:

```
theorem BiMap.getKeyOf ∀ (m: BiMap k v) (key: k) (value: v):
    m.get key = Some value ↔ m.keyOf value = Some key
theorem BiMap.getInjective ∀ (m: BiMap k v) (a b: k) (value: v)
    (atA: m.get a = Some value) (atB: m.get b = Some value): a = b
theorem BiMap.keyOfInjective ∀ (m: BiMap k v) (a b: v) (key: k)
    (atA: m.keyOf a = Some key) (atB: m.keyOf b = Some key): a = b
theorem BiMap.ext ∀ (a b: BiMap k v) (same: ∀ (key: k) => a.get key = b.get key): a = b
```

Reading:

```
theorem BiMap.getEmpty ∀ (key: k): (BiMap.empty: BiMap k v).get key = None
theorem BiMap.keyOfEmpty ∀ (value: v): (BiMap.empty: BiMap k v).keyOf value = None
theorem BiMap.containsReads ∀ (m: BiMap k v) (key: k): m.contains key = True ↔ m.get key ≠ None
theorem BiMap.containsValueReads ∀ (m: BiMap k v) (value: v):
    m.containsValue value = True ↔ m.keyOf value ≠ None
theorem BiMap.getInverse ∀ (m: BiMap k v) (value: v): m.inverse.get value = m.keyOf value
theorem BiMap.keyOfInverse ∀ (m: BiMap k v) (key: k): m.inverse.keyOf key = m.get key
theorem BiMap.inverseInverse ∀ (m: BiMap k v): m.inverse.inverse = m
theorem BiMap.memToList ∀ (m: BiMap k v) (key: k) (value: v):
    (key, value) ∈ m.toList ↔ m.get key = Some value
theorem BiMap.sizeToList ∀ (m: BiMap k v): m.size = m.toList.length
theorem BiMap.sizeInverse ∀ (m: BiMap k v): m.inverse.size = m.size
theorem BiMap.getToMap ∀ (m: BiMap k v) (key: k): m.toMap.get key = m.get key
```

`insertNew`, the one day 6 uses:

```
--| `insertNew` refuses exactly when the key or the value is taken.
theorem BiMap.insertNewNone ∀ (m: BiMap k v) (key: k) (value: v):
    m.insertNew key value = None ↔ (m.contains key = True ∨ m.containsValue value = True)

--| A fresh pair is always taken.
theorem BiMap.insertNewFresh ∀ (m: BiMap k v) (key: k) (value: v)
    (freshKey: m.contains key = False) (freshValue: m.containsValue value = False):
    (m.insertNew key value).isSome = True

-- After a successful insertNew (`inserted: m.insertNew key value = Some result`):
theorem BiMap.getInsertNew ...: result.get key = Some value
theorem BiMap.getInsertNewOther ... (other: k) (ne: other ≠ key): result.get other = m.get other
theorem BiMap.keyOfInsertNew ...: result.keyOf value = Some key
theorem BiMap.keyOfInsertNewOther ... (other: v) (ne: other ≠ value): result.keyOf other = m.keyOf other
theorem BiMap.sizeInsertNew ...: result.size = m.size + 1
theorem BiMap.insertNewFreshBoth ...: m.contains key = False ∧ m.containsValue value = False
```

`remove`:

```
theorem BiMap.getRemove ∀ (m: BiMap k v) (key: k): (m.remove key).get key = None
theorem BiMap.getRemoveOther ∀ (m: BiMap k v) (key other: k) (ne: other ≠ key):
    (m.remove key).get other = m.get other
theorem BiMap.keyOfRemove ∀ (m: BiMap k v) (key: k) (value: v):
    (m.remove key).keyOf value = (if m.get key = Some value then None else m.keyOf value)
theorem BiMap.removeAbsent ∀ (m: BiMap k v) (key: k) (absent: m.contains key = False): m.remove key = m
theorem BiMap.sizeRemove ∀ (m: BiMap k v) (key: k):
    (m.remove key).size = (if m.contains key then m.size - 1 else m.size)
```

`fromList`:

```
theorem BiMap.fromListNone ∀ (pairs: List (k, v)):
    BiMap.fromList pairs = None ↔ (¬ (pairs.map Pair.fst).Distinct ∨ ¬ (pairs.map Pair.snd).Distinct)
theorem BiMap.getFromList ∀ (pairs: List (k, v)) (m: BiMap k v)
    (built: BiMap.fromList pairs = Some m) (key: k) (value: v):
    m.get key = Some value ↔ (key, value) ∈ pairs
theorem BiMap.sizeFromList ... (built: BiMap.fromList pairs = Some m): m.size = pairs.length
theorem BiMap.toBiMapFromList ∀ (pairs: List (k, v)): pairs.toBiMap = BiMap.fromList pairs
```

(`keyOf` after `fromList` follows from `getFromList` and `getKeyOf`.)

## 4. The open question: adding a pair whose key or value is taken

Day 6 only ever adds fresh pairs: each step places an unplaced light at an
empty position (Day06.sw:92-116 **[checked]**). The question is what std's
add means in general, when `key` is bound to another value, or `value` to
another key, or both (to two different pairs).

- **(a) Checked, returning `Option`.** `insertNew`, as `Set.insertNew`:
  `None` unless both are free. Spec: §3.1, as simple as `Map.insert`'s
  plus one side condition. A caller that knows the pair is fresh writes
  `.orFail "…"` (or `match`); in day 6 that line *is* the check that no
  light is placed twice, for free.
- **(b) Replacing.** `insert`, as Haskell and Rust: remove `key`'s old
  pair and `value`'s old pair, then bind. Total, like `Map.insert`. But
  it loses up to two pairs without a sign, and its lemmas carry the loss:
  `(m.insert k v).get other` is `None` when `other` was `value`'s old key,
  and `size` may fall by one, stay, or grow by one. A program that only
  means to add fresh pairs gets no warning when it doesn't.
- **(c) Both, under two names.** `insertNew` checked, `insert` replacing:
  the house pattern exactly (`Set.insert` / `Set.insertNew`, `Map.insert`
  replacing), and what all three libraries above offer.

**Recommendation: (c) as the end state, built in two steps:**
`insertNew` now (day 6 needs it), `insert` with the replacing meaning
fixed now and written with its first user, as D3865 did for `Bag`'s
two-bag operations. Reasons, by the end state:

1. In a bijection, rebinding a taken key or value is not an addition but
   a deletion plus an addition. Doing it silently is the class of slip the
   type exists to rule out, as `Bag` exists to rule out a stored 0. So the
   name a newcomer meets first for "add a pair" should be the checked one
   in the docs, and the module doc says so.
2. Unlike `Bag.take` on an absent item (D3863: total, nothing lost), here
   the total version destroys data, so the `Option` is earned.
3. Keeping `insert` for the replacing meaning keeps `Map`'s reading of
   the word (`insert` always succeeds and overwrites) and matches Haskell
   and Rust, so nobody is surprised by `insert : … → Option …`.
4. Leaving `insert` unwritten until needed keeps std free of an unused
   definition with the most awkward lemmas of the set (§3's table).

`insertNew` refuses even when the pair is already there exactly
(`(key, value)` bound to each other): "new" means new, as in
`Set.insertNew`, and the spec stays a plain disjunction. A caller that
wants "already so is fine" tests `m.get key == Some value` first. This is
my call, mentioned here; it is easy to reverse before the build.

## 5. What can land at once

Nothing is worth landing before D?1-D?3: the type, every function and
every lemma name above is user-visible, and the internals (the `Agree`
proofs for insert and remove) are only useful with the type around them.
Matt answered the `Bag` questions within the morning, so waiting costs
little.

Day 6 doesn't wait on this: its `Layout` works today. If the AoC session
wants "where is this light" before `BiMap` lands, std already has

```
def Layout.positionOf (layout: Layout) (light: LightId): Option Position :=
  layout.lights.findKey (position placed => placed == light)
```

with `Map.findKeySome` as its spec (Map.sw:473 **[checked]**), O(n).

After the build, day 6 reads **[inferred]**:

```
type Layout = { lights: BiMap Position LightId }

def Layout.place (layout: Layout) (position: Position) (light: LightId): {Fail} Layout :=
  layout.lights.insertNew position light
    |> .orFail "light ${light.value} or row ${position.row}, column ${position.column} is used twice"
    |> (lights => { lights })

def Layout.unplaced (layout: Layout) (lights: Set LightId): List LightId :=
  lights.toList.filter (light => !layout.lights.containsValue light)

def Layout.positionOf (layout: Layout) (light: LightId): Option Position := layout.lights.keyOf light
```

`place` becomes `{Fail}`; its callers (`walkBorder`, `fillRing`,
`layOutBorder`) already are.

## 6. Build plan and size

Stage 1 (after D?1-D?3), one Sonnet lane, `crates/elab/src/std/BiMap/BiMap.sw`:

1. Probe: a type with two `[auto … Ord …]` parameters, `m.get` resolving
   both instances (5 minutes; if it fails, stop and report, since the
   type's shape depends on it).
2. Type, `Agree`, `empty`, `singleton`, readers, `inverse`, `toMap`,
   `insertNew`, `remove`, `fromList`/`toBiMap`, `==`, `Show`, `sameForward`
   and `ext`, the §3.1 lemmas, std tests, `examples/accept/bimap.sw`, the
   hash snapshot for the new example, guide ch. 6 and `docs/syntax.md`
   lines (a new std type; a tour line only if Matt wants one, per
   "tour is highlights").
   The two hard proofs are `Agree` after `insertNew` (two case splits,
   about 25 lines) and after `remove` (about 30) **[estimated]**.
   `Bag` was 416 lines with 36 theorems in one Opus lane of 16 min
   (SW-5501's ticket **[checked]**); this is a similar size.
   **Estimate: 30 min agent time** (Sonnet; std rather than std core).
3. Separately, DeepSeek: `x ∈ bimap` in membership.rs (as SW-5515 for
   `Bag`: 21 min), with an accepted example and the reject snapshots that
   list the containers. **20 min.**
4. AoC day 6 onto it (the AoC session's own work, or Sonnet, 10 min).

Later, with its first user: replacing `insert` with `getInsert`,
`getInsertOther` (three cases), `keyOfInsert…`, `sizeInsert`
(**20 min**, Sonnet).

## 7. Decisions for Matt

**D?1: add a std `BiMap`, a one-to-one map you can look up both ways,
whose "add a pair" refuses a taken key or value, with a replacing add
later? [rec: yes]**
- *Problem:* day 6 keeps where each light went as a map plus a set, and
  would search the whole map to find a light. Nothing ties the two
  together, and nothing stops a light being placed twice without
  notice.
- *Change:* a std type holding the map both ways round and a
  compiler-checked proof that they agree (free at run time), hidden
  behind its own functions like `Bag`. Adding a pair is `m.insertNew key
  value`, which gives nothing back when the key or the value is already
  used, as `Set.insertNew` does. A replacing `m.insert`, which first
  drops whatever pairs the key and value were in, gets that meaning now
  and is written when a program needs it.
- *Effect:* both lookups are fast (O(log n), measured nowhere yet;
  estimated from `Map`); day 6's "no light placed twice" becomes one
  `.orFail` line; proofs about the layout get the agreement for free.
  About 30 min of lane time **[estimated]**.
- *Options:* (a) checked add only; (b) replacing add only, as Haskell's
  and Rust's `insert` (silent loss of up to two pairs); (c) both, checked
  now and replacing later (rec).

**D?2: the names: type `BiMap k v`; `m.get key` and `m.keyOf value` for
the two lookups; `m.contains key` (and `key ∈ m`) and
`m.containsValue value`; `m.inverse` for the bimap turned round;
`m.insertNew`, `m.remove`, `m.size`, `m.toList`, `m.toMap`;
`BiMap.fromList` and `pairs.toBiMap`? [rec: yes]**
- *Problem:* user-visible std names, and the backward lookup has no
  `Map` name to copy (Haskell `lookupR`, Rust `get_by_right`, Guava
  `inverse().get`).
- *Change:* `BiMap` is the name in all three libraries, so search finds
  it; its doc opens "a one-to-one map". `keyOf` says what it gives in
  plain words ("the key of this value"), and `inverse` lets every
  forward function work backwards (`m.inverse.remove value`). Everything
  else is `Map`'s name with `Map`'s meaning. Alternatives: `OneToOneMap`
  or `Bijection` for the type; `getKey`, `lookupValue` or `getByValue`
  for the lookup; no `inverse`.
- *Effect:* day 6 reads `layout.lights.keyOf light` and
  `layout.lights.insertNew position light`.

**D?3: building a `BiMap` from a list gives `None` when a key or a value
repeats? [rec: yes]**
- *Problem:* `Map.fromList` keeps the later of two pairs with the same
  key; for a one-to-one map that would quietly drop pairs, as the
  replacing add does.
- *Change:* `BiMap.fromList pairs : Option (BiMap k v)`, `None` when two
  pairs share a key or a value (even two equal pairs); a caller in a
  `{Fail}` function writes `.orFail "…"`. Alternative: later pairs win,
  as Haskell's `fromList`.
- *Effect:* agrees with `insertNew` (it is `insertNew` folded over the
  list), and its spec is one line: `None` exactly when the keys or the
  values aren't distinct.

## 8. Tickets to file (if answered as recommended)

1. `BiMap` stage 1 (§6 step 2), Sonnet, 30 min **[estimated]**.
2. `x ∈ bimap` in membership.rs: done (SW-6141), with an accepted example
   and the containers listed in the errors' text.
3. AoC 2026 day 6 `Layout` onto `BiMap` (with the AoC session).
4. Replacing `BiMap.insert`, written with its first user (backlog).
