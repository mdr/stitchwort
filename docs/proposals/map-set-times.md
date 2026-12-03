# Declared times for `Map` and `Set` (SW-5704)

**Status:** 3 December 2026. Tier 1 (§5.1) is built: `Map.get`, `Map.insert` and
`Map.size` have declared times and `std/Set/Time.sw` has the `Set` lemmas. A probe with
day 3's shape proves `O (n * n * log2 n)` from them. Day 3 itself is still `E-NO-TIME`,
for a reason outside std (§11). No decision here is Matt's (§9). §§0 to 10 are the design
as written before the build; §11 says what the build found.

How claims are marked: **[checked]** read in the code at the place given; **[inferred]**
reasoning from that, not run; **[to probe]** to be settled by running it in phase 2.

## 0. In plain words

**The problem.** AoC 2026 day 3 puts its trees in a `Set` and looks two corners up per pair
of trees. `solvePart1.time` doesn't exist: `Map.get` and `Map.insert` compute with a
quotient and nobody has declared their times, so everything built on them (`Set`, most of
`Map`) is `E-NO-TIME`. Only `Map.toList` and `Map.insertWith` have declared times, and only
`Bag` is derived through them.

**The change.** No new mechanism. `@[time]` (SW-5607) and the balance invariant (SW-5612)
already do the hard part; what is missing is the declarations and the lemmas over them.
This note fixes the pattern once (one shape of bound for every walk down a tree, one for
every walk over all of it), lists every `Map` and `Set` operation with what it needs, and
orders them. Phase 2 does the first tier: `Map.get`, `Map.insert` and `Map.size`
declared, and a `Set/Time.sw` with `contains` and `insert` in O(log n) and `fromList` in
O(n log n).

**What it should do.** After phase 2, `solvePart1.time` and `solvePart2.time` exist for day
3, and `O (n * n * log2 n)` is provable from std's lemmas plus the constant bounds the day
already has [inferred; a scratch probe in phase 2 shows it]. The same lemmas serve any
program that keeps a `Set` or `Map` and looks things up. The remaining tiers are routine
Sonnet lanes on the same pattern (§6), except the two-map operations, which need a small
extension to `@[time]` first (§5.4).

## 1. What exists

- **The mechanism** (docs/syntax.md, "Declared times"; `crates/elab/src/time.rs`,
  `check_declared`) [checked]. A definition whose body has one `Quot.lift f' h q`, outside
  every `match`, `let` and lambda, may have its time declared by a theorem marked
  `@[time "f"]`. The elaborator makes the statement: `f`'s parameters and cost parameters, a
  representative `r`, `same: q = Quot.mk r`, then the time derived from the body with `f'`
  applied to `r`, `≤`, the declared function on the parameters. Any other statement is
  `E-TIME-BOUND`. The theorem must be in `f`'s namespace or its std file.
- **Balance** [checked]. `Map.Raw` carries `balanced: Map.Tree.Balanced tree`, kept by every
  operation, and `Map.Raw.heightLog` gives height ≤ `3 * log2 (size + 1) + 2` for every raw
  map (`std/Map/Raw.sw:1454`). So the bound holds for every representative, which is what a
  declared time needs.
- **Declared so far** (`std/Map/Map.sw`, "Time") [checked]: `Map.toList` (`2 * m.size + 5`)
  and `Map.insertWith` (levels × (largest comparison-plus-combination cost over the map's
  entries + 35) + 4), with the consumer lemma `Map.insertWithTimeAtMost` (a `bound` on that
  cost gives `(3 * log2 (m.size + 1) + 3) * (bound + 35) + 4`). `std/Bag/Time.sw` derives
  `Bag.add`, `Bag.fromList` and `Bag.entries` through them.
- **What a `Set` is** [checked]: a record around `Map k ()`. `Set.contains` is `key ∈
  set.items`, which is `Map.contains`, a `match` on `Map.get`; `Set.insert` is `Map.insert`;
  `Set.fromList` is a `foldLeft` of `Set.insert` from `Set.empty`, exactly `Bag.fromList`'s
  shape. None of `Set`'s own definitions lifts over a quotient.

## 2. The rule for a quotient type

This is the general rule, for `Map` and for any later quotient (a `Multiset` as lists up to
permutation, a rational as pairs up to scaling). Most of it is already how SW-5607 works;
it is written down here so that the next quotient doesn't rediscover it.

1. **No exact count exists.** The runtime holds one representative, and which one depends
   on how the value was built. Two equal maps can be different trees, so "the calls `get`
   makes" is not a function of the map. A time through a quotient is therefore always a
   **bound**, never a count, and theorems downstream of it are `≤`, never `=`.
2. **The declared time is a function on the quotient type itself.** That is what makes it
   representative-independent with no side proof: it can only use what the type's own
   operations expose (a map's `size`, a fold over its entries). It can't mention height.
3. **The bound must hold for every representative, so the shape facts it needs are
   invariants of the representative type**, not of the equivalence. `Map.Raw` carries
   balance for this reason. A quotient whose representatives can be arbitrarily bad (an
   unbalanced tree, an unsorted list) can only declare its worst case over all of them.
   Designing a quotient type for cost means choosing the representative type's invariants
   so that the worst representative is good enough.
4. **Declare only where the lift is.** One declaration per definition that itself contains
   `Quot.lift`; everything above derives. `Map.contains`, all of `Set` and all of `Bag` need
   no declaration: their times are derived through the declared ones, and are bounds because
   those are. A record around a quotient type (`Set` around `Map`) never needs `@[time]`.
5. **Declare the precise bound; state the convenient one as a lemma.** The declared function
   keeps the cost parameters as functions (§3) and is as tight as the quotient allows. A
   consumer lemma `f…TimeAtMost` turns it into a closed form under a hypothesis on the cost
   parameters, and an `O` theorem states the class. Callers use the `AtMost` lemma or the
   `O` theorem, never the declared function's body, so its constants can change.
6. **Names.** `T.fTime` (the declared function), `T.fTimeBound` (the `@[time "T.f"]`
   theorem), `T.fTimeAtMost` (closed form under a cost bound). This is what `toList` and
   `insertWith` already use, except that `O` theorems elsewhere are also called
   `…TimeBound`; in `Map.sw` the `@[time]` theorem has the name, and the `O` forms live in
   the `Time.sw` files (`Set.containsTimeBound`), so the two don't meet.
7. **The audit checks `≤`.** `cost_audit.rs`'s `declared_times_bound_the_calls_counted`
   runs each declared time against the counted calls at growing sizes; every new
   declaration gets a row there.

## 3. How a comparison's cost enters

`Map`'s operations are generic over `[auto ord: Ord k]`, so each `f.time` has a cost
parameter `compareTime: k → k → Nat` (SW-5596): a call `Ord.compare x y` costs `1 +
compareTime x y`. A caller at a known instance passes that instance's own cost (for `Nat`,
`Nat.compare.time`; for a derived order, the generated comparison's) [checked, docs/syntax.md
"Time functions"].

**In the declared time: the largest cost against a key of the map.** A lookup of `key`
compares it with keys on one path. Which keys depends on the tree, so the declared time
takes the largest `compareTime key kk` over *all* the map's keys, a fold over the entries,
which every tree of the map agrees on. `Map.insertWithTime` already does this, written out
inline. This is the right choice over a single `bound: Nat` parameter because:

- a cost parameter must be a function (the mechanism fixes the parameters), and
- it stays true for keys whose comparison isn't constant. Comparing two `Text`s costs up to
  the shorter one's length; with the fold, a map of words gets O(log n · longest key), with
  nothing extra to prove.

**In the consumer lemmas: a `bound` and a `cheap` hypothesis.** `∀ (kk: k) => compareTime key
kk ≤ bound` for one operation, `∀ (a b: k) => compareTime a b ≤ bound` for a fold of them.
This is `Bag.addTimeAtMost`'s shape. The bound is then `levels * (bound + c) + d` with
`levels = 3 * log2 (size + 1) + 3`.

**In `O` theorems: a comparison of constant cost.** `Set.contains.time ∈ O (log2 n) where n
:= set.size, compareTime := a b => c`. These are for the docs, hover and `stitchwort doc`.
A caller at a known instance can't use them directly, because its cost function is the
instance's, not the constant lambda; it uses the `AtMost` lemma with its own `cheap` proof.
(This is the "we don't compose with O yet" finding of
`docs/reviews/SW-5665-big-o-literature.md` §6.1. SW-5696's `Cost.times` and `Cost.sumBy`
don't change it: they compose bounds over sizes, not over cost parameters. A rule
"`O` with `compareTime := a b => c` gives `O` for any `compareTime` bounded by `c`" needs
the time to be monotone in its cost parameter, which is true of every derived time but
isn't a theorem. Finding F1.)

**Each key type gets one lemma: its comparison is constant.** `Nat.compareTimeAtMost` (≤ 3)
exists in `List/SortTime.sw`. `Int.compare` is a `match` then `Nat.compare`, so `≤ 4`
[inferred]; it is missing and day 3 needs it (its keys are records of two `Int`s). It
belongs with SW-5706 (Int time lemmas); phase 2 adds it if that ticket hasn't landed. A
derived order is `T.%compare`, field by field with `Ordering.andThen`
(`crates/elab/src/derive_ord.rs`) [checked], so a record of constant-cost fields is
constant; the program proves that for its own key type, as day 1 did for `ContainerId`
(`idCompareAtMost`). Whether a program can state it for a brace record, whose comparison is
the `%`-named `Coords.%compare`, is **[to probe]** in phase 2; if it can't, that is a
finding to file (F2), with the workaround of matching both records and letting
`arithmetic` see the fields' costs.

## 4. The two shapes of bound

Every single-map operation is one of two shapes, and each shape gets its plumbing once.

**A walk down one path** (`get`, `insert`, `insertWith`, `remove`, `alter`, `adjust`,
`below`, `above`, `min`, `max`, `popMin`). On trees: `op.time … t ≤ (height t + 1) * (maxOf
g t + c)`, by induction, where `g kk vv` is what one level costs in cost parameters
(`compareTime key kk`, plus `fTime value vv` for `insertWith`) and `c` covers the level's
own calls (2 for `get`; 35 for an insertion with its rebalancing, as today). On maps:

```
--| At most this many levels in any tree of the map ([`Map.Raw.heightLog`]).
def Map.levels (m: Map k v [ord := o]): Nat := 3 * Nat.log2 (m.size + 1) + 3

--| The largest `g key value` over the map's entries, 0 for none.
def Map.maxCost (m: Map k v [ord := o]) (g: k → v → Nat): Nat :=
  m.foldLeft 0 (most kk vv => Nat.max most (g kk vv))

def Map.getTime [auto ord: Ord k] (m: Map k v) (key: k) (compareTime: k → k → Nat): Nat :=
  m.levels * (m.maxCost (kk vv => compareTime key kk) + 2) + 3

@[time "Map.get"]
theorem Map.getTimeBound ∀ [auto ord: Ord k] (m: Map k v) (key: k) (compareTime: k → k → Nat)
    (r: Map.Raw k v) (same: m.raw = Quot.mk r):
    1 + (Map.raw.time m + Map.Raw.get.time key r compareTime) ≤ Map.getTime m key compareTime

theorem Map.getTimeAtMost ∀ [auto ord: Ord k] (m: Map k v) (key: k) (compareTime: k → k → Nat)
    (bound: Nat) (cheap: ∀ (kk: k) => compareTime key kk ≤ bound):
    Map.getTime m key compareTime ≤ (3 * Nat.log2 (m.size + 1) + 3) * (bound + 2) + 3
```

(The constants and the exact left-hand side are the elaborator's; `E-TIME-BOUND` prints the
statement wanted.) One shared lemma takes the tree bound to the map bound, so each
operation's `@[time]` proof is its tree induction plus one line:

```
theorem Map.Raw.pathCostAtMost ∀ (r: Map.Raw k v [ord := o]) (g: k → v → Nat) (c: Nat):
    (Map.Tree.height r.tree + 1) * (Map.Tree.maxOf g r.tree + c)
      ≤ (Map.ofRaw r).levels * ((Map.ofRaw r).maxCost g + c)
```

`Map.insertWithTime` is restated through `Map.levels` and `Map.maxCost` (the same function,
by unfolding), so that all the path operations read alike. `Map.insertWithTimeAtMost`'s
statement doesn't change, so `Bag/Time.sw` is untouched.

`Map.insert`'s time is its own declaration, not `insertWith`'s: its body lifts
`Map.Raw.insert`, which is `Map.Raw.insertWith (new old => new)`, one call more, with a
combination that costs nothing. `Map.insertTime m key value compareTime := m.levels *
(m.maxCost (kk vv => compareTime key kk) + 35) + 5`, proved from the existing
`Map.Tree.insertWithTimeAtMost` with `fTime := a b => 0`.

**A walk over the whole tree** (`toList`, `foldLeft`, `map`, `mapWithKey`, `filter`,
`filterMap`). `c * m.size + d` plus, where the operation takes a function, the sum of its
cost over the entries, which is again a fold the quotient respects: `Map.foldLeftTime m
initial f fTime` is `2 * m.size + d` plus the fold of `fTime` along the entries in key
order. (`fTime` takes the accumulator, so the declared time threads the fold itself; this
is the one place the declared function is as long as the operation.) `filter` and
`filterMap` rebuild a tree from the kept entries; their cost is the walk plus the rebuild,
linear if the rebuild is `fromDistinctAscending`-style, else n log n [to read when that
tier starts].

**`size` is neither**: `Map.sizeTime m := 3`, a constant (`Map.Tree.size` reads the stored
size). It is in tier 1 because `Set.size`, `isEmpty` and `Set.isEmpty` are common in loop
conditions and cost nothing to declare.

## 5. Every operation

"Lifts" means the definition itself has a `Quot.lift` and needs a declaration; "derives"
means its time appears once what it calls has one, and it needs only lemmas.

### 5.1 Tier 1: lookups and insertion (phase 2 of this lane)

| Operation | How | Bound | Notes |
| --- | --- | --- | --- |
| `Map.get` | lifts; declare | O(log n) | `Map.Tree.getTimeAtMost` is a new tree induction |
| `Map.insert` | lifts; declare | O(log n) | from `Map.Tree.insertWithTimeAtMost` |
| `Map.size` | lifts; declare | O(1) | |
| `Map.contains`, `Map.getOr` | derive | O(log n) | `Map.containsTimeAtMost`, `Map.getOrTimeAtMost` |
| `Map.isEmpty`, `Map.empty`, `Map.singleton` | derive | O(1) | `empty` and `singleton` are `Quot.mk`, which costs its argument |
| `Set.contains`, `Set.insert`, `Set.insertNew` | derive | O(log n) | `Set/Time.sw` |
| `Set.empty`, `Set.singleton`, `Set.size`, `Set.isEmpty` | derive | O(1) | |
| `Set.fromList`, `List.toSet` | derive | O(n log n) | the fold lemma of `Bag/Time.sw`, for `Set.insert` |

The `Set` lemmas are in the set's own size, `set.size`, with these beside them:
`Set.sizeInsertAbove` (inserting never shrinks), `Set.sizeFromList: xs.toSet.size ≤
xs.length` (missing today [checked by grep]; from `Set.sizeInsert`), and so
`Set.fromListTimeAtMost` in `xs.toSet.size` (O(n log d), `Bag`'s form) and its corollary in
`xs.length` alone. `O` forms: `Set.contains.time ∈ O (log2 n) where n := set.size`,
`Set.insert` likewise, `Set.fromList.time ∈ O (n * log2 n) where n := xs.length`, each with
`compareTime := a b => c` and written out where an `auto` parameter stops the sugar, as
`Bag.fromListTimeBound` is.

### 5.2 Tier 2: the other path operations (one Sonnet lane, est. 40 min)

`Map.remove` (needs `Map.Tree.removeTimeAtMost`, with `glue` and `deleteMin`: the longest
induction here), `Map.alter` and `Map.adjust` (a `get` then an insert or remove on the raw
map), `Map.below`, `Map.above`, `Map.min`, `Map.max`, `Map.popMin`; then `Set.remove`,
`Set.min`, `Set.max`, `Set.popMin`, `Set.below`, `Set.above` derive. `Bag.count`,
`Bag.contains` and `Bag.take` derive from tier 1 and this tier.

### 5.3 Tier 3: whole-map walks (one Sonnet lane, est. 45 min)

`Map.foldLeft`, `Map.map`, `Map.mapWithKey`, `Map.filter`, `Map.filterMap` declared; then
derived: `Map.keys`, `Map.values`, `Map.find`, `any`, `all`, `count`, `foldRight`, the
`maxBy` family, `Set.toList`, `Set.foldLeft`, `Set.filter`, `Set.any`, `Set.all`,
`Set.count`, `Set.sumBy`, `Set.map`, `Map.keySet`, `Map.fromKeys`, `Bag.size`,
`Bag.toList`, `Bag.mostCommon`. Also `Map.fromList` (a `Quot.mk` of
`Map.Raw.fromListFast`, so it derives; it needs the O(n log n) lemma for the raw build).

### 5.4 Tier 4: two maps (needs a mechanism change first)

`Map.union`, `unionWith`, `intersectWith`, `difference`, and `Set.union`, `intersect`,
`difference`, `unionAll`, go through `Map.liftBinary`, which lifts over the first map
and, in `Map.liftBinaryRaw`, over the second [checked, `Map.sw:149-180`]. Each of the two
has one lift, so each could be declared, but they take the raw operation `op` as a
function parameter, whose cost parameter is a function of two *representatives*
(`opTime: Map.Raw k v → Map.Raw k w → Nat`). A declared time for `liftBinary` would have to
bound `opTime` on representatives it can't name, so no useful one exists at that
generality: rule 2 of §2 fails for a higher-order lift. Two ways out, to be chosen in that
lane's own note: define each two-map operation with its own pair of lifts (more source,
no mechanism change, but `@[time]` must then accept a lift nested in a lifted lambda:
one representative and one `same` per lift, in order), or let a declared time state a
hypothesis on a cost parameter (`opTime a b ≤ g (size a) (size b)`), which is a new kind
of statement. Either is a change to how the elaborator makes the statement, so it is an
Opus lane with its own test shapes, not part of this one. `Set.disjoint` is `any` of
`contains` and derives after tier 3, as do `Map.decEq`, `Map.compare` and `Set.compare`,
which walk `toList`s.

### 5.5 The list of what is missing: where it lives

Not in `aoc-2026-bounds.md`. That note is a dated plan for days 1 and 2, and its lane chain
is finished; a std worklist there would be read as part of a plan that is over. The list
is §5 of this note, which stays the worklist until the tiers are done, and
`aoc-2026-bounds.md` §3.4 gets a one-line pointer here. What std *has* declared is listed
in docs/syntax.md, "Declared times", which each tier updates; when tier 4 lands this
note's table is history and syntax.md is the reference.

## 6. Order, and why

1. **Tier 1** first: it unblocks day 3 and is what every "seen set" and lookup-table
   program uses. It also fixes the shared pieces (`Map.levels`, `Map.maxCost`,
   `Map.Raw.pathCostAtMost`) that make tiers 2 and 3 routine.
2. **Tier 2** next: same plumbing, only new tree inductions. AoC searches use `popMin`
   (priority queues) and `remove`.
3. **Tier 3**: needs the fold-of-costs declared time, the one new idea after tier 1.
4. **Tier 4** after its mechanism lane.

Tiers 2 and 3 don't touch each other's theorems and can run in parallel, but both add to
`Map.sw`'s "Time" section, so run them one after the other or expect a textual conflict.

## 7. Phase 2 of this lane (est. 75 min, likely 45)

Committed in stages; `check --std` on each touched file after each.

- **A. `Map.sw`, "Time"** (est. 30 min): `Map.levels`, `Map.maxCost`,
  `Map.Raw.pathCostAtMost`; `Map.insertWithTime` restated through them;
  `Map.Tree.getTimeAtMost`; `Map.getTime` with its `@[time]` theorem and `AtMost` lemma;
  `Map.insertTime` likewise; `Map.sizeTime`; `Map.containsTimeAtMost`,
  `Map.sizeInsertAbove`.
- **B. `Set/Time.sw`** (est. 25 min): the tier 1 `Set` rows above, with `Set.sizeFromList`
  in `Set/Spec.sw`.
- **C. Probe, audit and docs** (est. 20 min): a scratch file with day 3's shape (a record
  key with a derived order, a `Set` built from a list, two lookups per pair) proving an
  explicit bound and `O (n * n * log2 n)`; then `check` of `Aoc.Year2026.Day03` to see that
  `solvePart1.time` is made, or which `E-NO-TIME` is next. Rows for `Map.get`, `Map.insert`
  and `Set.contains` in `cost_audit.rs`'s declared-times test. docs/syntax.md's list of
  declared times; the "O(log n)" doc lines on `Set.contains` and `Map.get` pointing at the
  theorems; the prelude hash snapshot re-recorded (new definitions in `Map.sw`; a hash that
  moves without its declaration changing would be looked at).

Tests: `check --std` of `Map/Map.sw`, `Set/Set.sw`, `Set/Spec.sw`, `Set/Time.sw`,
`Bag/Time.sw` (its proofs name `Map.insertWithTimeAtMost`); `hash_stability::prelude`;
the one audit test by name; `check` of the day 3 namespace.

**Stop conditions.** If the statement the elaborator wants for `Map.get` or `Map.insert`
can't be proved as it stands (a `match` at the root, a cost parameter in an order the
bound can't use), stop and report with the `E-TIME-BOUND` label. No existing theorem's
statement changes in this plan; if one would have to, stop.

## 8. Risks

- **Day 3 may have a next blocker behind this one** [to probe]. Its solvers also pass a
  closure through a record method (`countSquares`'s `canBeTopRight`), compare `Int`s with
  `==` and `>`, and use `Frame`'s instance in `turnRight`. Each is a shape stage 3 handles
  on paper; the day's `check` in stage C says whether it does.
- **Naming a derived comparison's time** (§3, F2) [to probe].
- **`Map.sw` grows** by about 150 lines in a file every program loads from the std cache.
  Declared times must be where the operation is, so they can't move to a `Time.sw`; the
  lemmas that aren't `@[time]` could. If stage A's `check --std` time for `Map.sw` moves
  noticeably, the `AtMost` lemmas go to a new `Map/Time.sw` and only the declarations stay.

## 9. Decisions

None for Matt. The calls below are the lane's, reversible, and recorded for the
orchestrator:

- The worklist lives here, with a pointer from `aoc-2026-bounds.md` (§5.5).
- Phase 2 is tier 1 only; tiers 2 to 4 are tickets (§6).
- `Map.insert` gets its own declared time, not a rewrite of the definition onto
  `Map.insertWith`.
- `Map.insertWithTime` is restated through the new helper definitions; its lemma's
  statement is unchanged.

## 10. Findings to file

- **F1.** No rule takes an `O` theorem stated at a constant cost parameter (`compareTime :=
  a b => c`) to a caller whose cost function is merely bounded by `c`; callers go through
  the `AtMost` lemma. A monotonicity theorem for derived times in their cost parameters
  would close it. For the SW-5665 pilot to weigh.
- **F2.** [to probe] Stating "this record's derived comparison costs at most `c`" in a
  program, when the comparison is `T.%compare`.
- **F3.** `Int.compareTimeAtMost` is missing (add to SW-5706).
- **F4.** No useful declared time exists for `Map.liftBinary`, which takes its raw
  operation as a parameter: tier 4's blocker, with two ways out (§5.4). Opus, a short
  note first.
- **F5.** Tiers 2 and 3 as two Sonnet tickets (§5.2, §5.3).
- **F6.** `cost-bounds.md` §9's stage 6 row and `aoc-2026-bounds.md` §3.4 still describe
  `H(s) = s` and trusted entries as live options; both were overtaken by SW-5612. A
  one-line status edit each.

## 11. What the build found (phase 2)

**Built as designed.** The elaborator accepted the statements of §4 as written; the
constants are `Map.getTime = levels * (maxCost + 2) + 4`, `Map.insertTime = levels *
(maxCost + 35) + 5`, `Map.sizeTime = 5`, and for sets `(3 * log2 (set.size + 1) + 3) *
(bound + 2) + 7` (`contains`) and `… * (bound + 35) + 7` (`insert`). `Nat.squareLog2SuccLe`
(`n * n * (log2 n + 1) ≤ 2 * (n * n * log2 n) + 1`) was added to `Nat/Bits.sw`, since a
bound of `n * n` lookups is stated as `n * n * log2 n`.

**The probe.** A program with day 3's shape (a `Set` of a two-`Int` record built with
`toSet`, then `pairs.count` with two lookups per pair, `&&` between them) proves
`solve.time ∈ O (n * n * Nat.log2 n) where n := trees.length` from
`Set.fromListTimeAtMostLength`, `Set.containsTimeAtMost`, `Set.sizeFromList`,
`List.lengthPairsDouble` and day 3's own `pairsTimeIs` and `countTimeAtMost`: 150 lines,
of which the solver's part is about 60.

**Day 3 is still blocked, by its key type's instance (F8).** `Location` is `Coords YDown`,
and `Coords` has a type parameter, so its derived instance `Coords.%instOrd` is a
definition with a parameter. Passing it to `Set.contains` is then a call, whose time the
derivation tries to make and can't: the instance's body is a record of partly applied
functions (`Coords.%decide` given 1 argument of 3). The chain `check` reports:
`Forest.hasTree` → `Coords.%instOrd` → `Coords.%instDecEq` → "applies `Coords.%decide` to 1
arguments where it takes 3". The same stops every instance with parameters: `Set (Int,
Int)` (`Pair.instOrd`), `Set (List Nat)` (`List.instOrd`), and a record with a type
parameter. A set of `Nat`s or of a record without parameters works, because its instance
is a constant. The fix is in `crates/elab/src/time.rs`, not std: building a dictionary
stores functions and calls none, so a partly applied function that is only stored should
cost its arguments; the methods are already charged where they are called
(`known_dictionary`). An Opus lane, with audit shapes for a pair key and a parameterised
record key.

Fixed in SW-5726: a partly applied function costs its arguments where it is built, so an
instance with parameters has a time (`crates/elab/src/time.rs`, "Partly applied
functions"), and the audit has exact shapes for a pair, a list, a record with a type
parameter and a list of pairs.

**F2, answered.** A program can't write `Spot.%compare.time` (`E-PARSE` at `.%`), but it
doesn't need to: a definition with the same body as the generated comparison's cost
(`Int.compare.time a.x b.x + Int.compare.time a.y b.y + Ordering.andThen.time … + 2`) is
equal to it by computing, since records have eta, and the lemmas take it as
`compareTime`. docs/syntax.md, "Declared times", shows it. Passing `_` for `compareTime`
doesn't work (`arithmetic` needs the goal known).

**A check-cache fault (F7).** After `check --std Bag/Time.sw` (or `Set/Time.sw`) has
written that file's cache entry, a program that uses a lemma from it and then
`List.foldLeftTimeAtMost` fails in `arithmetic`: the goal's `List.foldLeft.time` and the
lemma's `Std.List.foldLeft.time` are two definitions. With `--no-cache` it checks. It
happens on main's std too (reproduced with `Bag.entriesTimeIs`), so it predates this lane;
it would bite day 3's `Proofs/Cost.sw`, which uses both kinds of lemma. Fixed in SW-5727:
`Bag/Time.sw`'s entry held the `List.foldLeft.time` it had made, and was replayed after
`List/Time.sw`, checked afresh, had made its own; replay now keeps one per definition
(`crates/elab/src/cache/mod.rs`, "Time functions").

**More findings.**

- **F9.** `f.time ∈ O (…) where …` refuses a function with an `auto` parameter
  (`E-COST-BOUND`), so every `O` theorem about `Set`, `Map` and `Bag` is written out as
  `Cost.O` over a tuple of the arguments and gets no hover line.
- **F10.** The probe's `solveAtMost` takes over 250 million evaluation steps (about 15 s),
  unfolding the record projection `Forest.trees` under `arithmetic`.
