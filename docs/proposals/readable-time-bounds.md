# Time bounds that read aloud (SW-5741)

Status: design, for Matt's decisions (D3934, D3935). Paper only: nothing here was built or
run. Claims are marked [checked] (read in the source), or [inferred].

Builds on `docs/proposals/cost-bounds.md` (D3876: public bounds read as `O(…)` with the
size named), D3906 to D3908 (`O` means "every input", with a hidden `+ 1`), and
`docs/proposals/map-set-times.md` (findings F1 and F9, now SW-5710 and SW-5728).

## 0. In plain words

**The problem.** Matt read this in std and couldn't tell what it said:

```
theorem Set.fromListTimeBound ∀ [auto ord: Ord k] (c: Nat):
    Cost.O ((xs: List k) => xs.length * Nat.log2 xs.length)
           ((xs: List k) => Set.fromList.time xs (a b => c))
```

It means: building a set from n keys is O(n log n), if a comparison costs c. Three things
hide that. The readable form, `f.time ∈ O (…) where n := …`, refuses any function that
takes an `Ord` (SW-5728). The assumption about the comparison is an argument, `(a b => c)`,
and it says "costs exactly c", which no real comparison does, so no caller can use the
theorem (SW-5710). And because the statement is written by hand, hover on `Set.fromList`
shows no time line.

**The change.** Two additions to the bound statement, and a rewrite of std's theorems:

```
theorem Set.fromListTimeBound ∀ (c: Nat):
    Set.fromList.time ∈ O (n * log2 n) where n := xs.length, compare costs ≤ c
```

1. The statement form accepts functions with `auto` parameters. The bound then holds for
   every instance.
2. A new item after `where`, `compare costs ≤ c`: "each call of `compare` costs at most
   `c`". It becomes a hypothesis of the theorem, so the theorem holds for any comparison
   whose cost is at most `c`, not only for one that costs exactly `c`.

**What it should do.** Every `O` theorem about `Set`, `Map`, `Bag` and sorting reads as one
line a newcomer can say aloud, and hover on the function shows it: "time O(n * log2 n), n =
xs.length, when compare costs ≤ c, proved". Five existing std theorems get strictly
stronger (§5), and a program can apply them to its own key type in one line, which closes
SW-5710 without a monotonicity theorem. No statement gets weaker. [estimated: about 2 h 15
min of lane time in three stages, §7.]

## 1. What exists

- `f.time ∈ O (g) where n := e, …` elaborates to `Cost.O g' t'` under `f.time`'s leading
  implicit parameters, where `g'` and `t'` are functions of `f.time`'s arguments, nested as
  pairs (`crates/elab/src/cost.rs`) [checked]. An item that names one of `f.time`'s
  parameters fixes it: `fTime := x => k`.
- It refuses a parameter that isn't explicit once the leading implicits are done:
  `E-COST-BOUND`, "only its leading parameters may be implicit, and none may be `auto`"
  (`cost.rs`, `bounded`) [checked]. `Set.fromList.time` is `∀ [k: Type] [auto ord: Ord k]
  (xs: List k) (compareTime: k → k → Nat) → Nat`, so it is refused.
- A function that calls a function argument `f`, or a method `compare` of a dictionary, has
  a cost parameter named after it: `fTime`, `compareTime`, `addTime` (docs/syntax.md,
  "`f.time`") [checked]. The rule "the cost parameter of `x` is `xTime`" has no exceptions
  in the docs.
- Hover and `stitchwort doc` find bounds by the shape of the theorem's statement as the
  elaborator builds it (`crates/driver/src/cost_bounds.rs`) [checked]: Pis, then `Cost.O`
  of two lambdas whose arguments are bound by `let`s of projections. Std's hand-written
  `Cost.O` theorems use `args.fst` directly, so they aren't found [inferred from the
  recogniser's doc comment].
- Std's `O` theorems today [checked by grep]:

  | Theorem | Form | Cost assumption |
  |---|---|---|
  | `Set.containsTimeBound`, `Set.insertTimeBound`, `Set.fromListTimeBound` | raw `Cost.O` | exactly `c` |
  | `Bag.fromListTimeBound` | raw `Cost.O` | exactly `c` |
  | `List.sortWithTimeBound` | sugar | exactly `k` (`leTime := x y => k`) |
  | `Bag.entriesTimeBound`, `List.zipWithNextTimeBound`, `Text.linesTimeBound`, `Text.trimTimeBound` | sugar | none needed |
  | `List.mapTimeBound`, `List.anyTimeBound` | sugar | none: the bound mentions the cost, `O (xs.sumBy fTime + n)` |

  `Map` has no `O` theorems, only the explicit `…TimeAtMost` lemmas.

## 2. The target

Std, as it would read. `log2` is `Nat.log2`, imported by name as the AoC days do.

```
-- Set
theorem Set.containsTimeBound ∀ (c: Nat):
    Set.contains.time ∈ O (log2 n) where n := set.size, compare costs ≤ c

theorem Set.insertTimeBound ∀ (c: Nat):
    Set.insert.time ∈ O (log2 n) where n := set.size, compare costs ≤ c

theorem Set.fromListTimeBound ∀ (c: Nat):
    Set.fromList.time ∈ O (n * log2 n) where n := xs.length, compare costs ≤ c

-- Map (new: Map has no O theorems today)
theorem Map.getTimeBigO ∀ (c: Nat):
    Map.get.time ∈ O (log2 n) where n := m.size, compare costs ≤ c

theorem Map.insertTimeBigO ∀ (c: Nat):
    Map.insert.time ∈ O (log2 n) where n := m.size, compare costs ≤ c

theorem Map.insertWithTimeBigO ∀ (c: Nat):
    Map.insertWith.time ∈ O (log2 n) where n := m.size, compare costs ≤ c, f costs ≤ c

theorem Map.toListTimeBigO: Map.toList.time ∈ O (n) where n := m.size

theorem Map.sizeTimeBigO: Map.size.time ∈ O (1)

-- Bag
theorem Bag.addTimeBound ∀ (c: Nat):
    Bag.add.time ∈ O (log2 d) where d := bag.entries.length, compare costs ≤ c

theorem Bag.fromListTimeBound ∀ (c: Nat):
    Bag.fromList.time ∈ O (n * (log2 d + 1))
      where n := xs.length, d := xs.toBag.entries.length, compare costs ≤ c

-- Sorting
theorem List.sortWithTimeBound ∀ (k: Nat):
    List.sortWith.time ∈ O (n * log2 n) where n := xs.length, le costs ≤ k
```

Read aloud: "`Set.fromList`'s time is in O of n log n, where n is the list's length and
`compare` costs at most c."

(The Map names are a wart: `Map.getTimeBound` and its four siblings are already taken by
the `@[time]` declarations. The stage 3 lane picks the names; renaming the declarations to
`…TimeDeclared` so that `…TimeBound` means the `O` theorem everywhere is the better end
state, and is the orchestrator's call.)

An AoC day's own bound doesn't change, because a solver at a concrete key type has no
`auto` and no cost parameter. Day 1 already reads well [checked]:

```
theorem part1Bound: solvePart1.time ∈ O (n * log2 n) where n := ids.length
```

What changes for a program is how it gets a std bound for its own key type. Today it
can't; after the change it applies the theorem to its comparison's cost and the lemma that
bounds it (for `Nat` keys, `Nat.compareTimeAtMost`, which is `∀ (m n: Nat):
Nat.compare.time m n ≤ 3` [checked]):

```
-- Cost.O (xs => …n * log2 n…) (xs => Set.fromList.time xs Nat.compare.time)
let build := Set.fromListTimeBound 3 Nat.compare.time Nat.compareTimeAtMost
```

and a generic helper in a program states its own bound the same way as std:

```
def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctBound ∀ (c: Nat):
    distinct.time ∈ O (n * log2 n) where n := xs.length, compare costs ≤ c
```

An honest limit: AoC proofs will still mostly go through the `…AtMost` lemmas and
`arithmetic`, because adding up several calls is easier with explicit numbers than with
`Cost.add` and `Cost.comp`. This proposal makes the `O` theorems readable and usable; it
doesn't make composing them the shorter proof.

## 3. The options

### 3.1 `auto` parameters in the statement form

| Option | What it does | Trade-off |
|---|---|---|
| **A1. Generalise (recommended)** | A leading `auto` parameter is treated as a leading implicit is today: it becomes a parameter of the whole statement, `∀ [k: Type] [auto ord: Ord k] => Cost.O …`. | The theorem holds for every instance, which is what std's hand-written theorems say now. A dozen lines in `infer_big_o`'s loop [inferred]. |
| A2. Resolve | Search for an instance at the statement. | Only works at a concrete key type; a std theorem about every `Ord k` can't be stated. |
| A3. Leave | Keep writing `Cost.O` over tuples. | The problem Matt reported. |

A1's rule: `auto` parameters may appear among the leading implicits, in any order. One
after an explicit parameter stays refused; none of std's time functions has one [inferred:
cost parameters come last, dictionaries first].

### 3.2 Stating the cost of a function-valued argument

Three ways to get from "exactly c" to "at most c":

| Option | Statement elaborates to | Trade-off |
|---|---|---|
| **B1. A hypothesis (recommended)** | `∀ (compareTime: k → k → Nat), (∀ (a b: k) => compareTime a b ≤ c) → Cost.O g (xs => f.time xs compareTime)` | Strictly stronger than today's. Proved from the `…AtMost` lemmas, which already take exactly this hypothesis, so the std proofs barely change. Callers apply the theorem to their comparison. |
| B2. Keep "exactly c", add monotonicity (SW-5710 as filed) | unchanged, plus a generated theorem per time function: "larger cost parameter, larger time" | The elaborator would have to generate and prove a monotonicity theorem for every derived time, and each caller would chain two theorems. Much more machinery for the same result. |
| B3. Bound the cost with `O` too | hypothesis `Cost.O (p => 1) (p => compareTime p.fst p.snd)` | Same strength as B1, but callers must build a `Cost.O` proof where they have a plain `≤` lemma (`Nat.compareTimeAtMost`) to hand. |

With B1 the constants hidden by `O` are chosen after the comparison and `c` are known. In
the proofs they depend only on `c` (`3 * (c + 35)` and the like), and the statement doesn't
promise more than a caller with one fixed comparison needs. The form uniform in the
comparison (`∀ c, ∃ constants, ∀ compareTime …`) isn't a `Cost.O` term, since `Cost.O` has
no side condition on its domain, so std's `Cost.*` lemmas wouldn't apply to it; not
proposed.

**What it can't say.** `compare costs ≤ c` is one number for every pair of keys. A `Text`
key's comparison costs up to the shorter text's length, so a map of words isn't covered:
that stays with the `…AtMost` lemmas, whose hypothesis is per key (`∀ kk, compareTime key
kk ≤ bound`), and the declared times, which take the largest cost in the map. The bound
after `≤` is elaborated outside the function's arguments, so `compare costs ≤ key.length`
is an error with a note pointing there (§3.6).

**How it is written.** This is the user-visible part, D3934:

| Option | Reads | Trade-off |
|---|---|---|
| **S1. `compare costs ≤ c` (recommended)** | "`compare` costs at most c" | Names the thing the reader knows (`compare`, `f`), never the plumbing (`compareTime`). One new word, `costs`, special only in this position. |
| S2. `compareTime ≤ c` | "`compareTime` is at most c" | No new word. But it compares a function with a number, which means nothing elsewhere in the language, and shows the reader a parameter they never wrote. |
| S3. `compare costs O (1)` | "`compare` is constant time" | The textbook phrase, and no `∀ (c: Nat)` on the theorem. But `O` here wouldn't be `Cost.O` applied the usual way, and it invites `costs O (m)`, which needs a way to name sizes of the method's arguments. Could be added later as shorthand for S1 with the sugar binding `c`; not now. |

With S1, `x costs ≤ e` refers to `f.time`'s parameter `xTime`, of any type `A₁ → … → Nat`,
and adds the hypothesis `∀ (a₁: A₁) … => xTime a₁ … ≤ e`. `e` is any `Nat` expression in
the theorem's scope: a parameter (`∀ (c: Nat)`) or a literal. The existing `fTime := x =>
k` stays, since fixing a parameter is still the way to bound a function at one value of a
non-cost argument; std stops using it for costs.

### 3.3 The `…AtMost` forms

```
theorem Map.getTimeAtMost ∀ [auto ord: Ord k] (m: Map k v) (key: k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (kk: k) => compareTime key kk ≤ bound):
    Map.get.time m key compareTime ≤ (3 * Nat.log2 (m.size + 1) + 3) * (bound + 2) + 4
```

| Option | Trade-off |
|---|---|
| **C1. No sugar (recommended)** | They stay as they are: the precise layer under the `O` theorems, read by people writing cost proofs (D3876: public bounds read as `O`, exact counts internal). Each gets a doc line naming its `O` theorem, and the reverse. |
| C2. The same `where` on a `≤` statement: `Map.get.time ≤ (3 * log2 (n + 1) + 3) * (bound + 2) + 4 where n := m.size, compare costs ≤ bound` | Reads better, but the generated hypothesis is over all pairs of keys, and today's is per key (`compareTime key kk`). That is a **weaker theorem**: with `Text` keys the per-key bound is `key.length`, and no bound holds over all pairs. It would also reorder the lemmas' arguments under every caller. |
| C3. State them with `m.levels` in place of `3 * Nat.log2 (m.size + 1) + 3` | The same statement by unfolding, and shorter. Whether `arithmetic` in callers still closes its goals with `m.levels` as an atom is unknown; one file's pilot would tell. A follow-up at most. |

So the recommendation is to leave them, D3935. What made them hard to read in Matt's
example was that the `O` theorem looked like one of them.

### 3.4 Hover and `stitchwort doc`

One line per proved bound on the function, as today, with the cost assumptions after
"when":

```
Set.fromList
  time O(n * log2 n), n = xs.length, when compare costs ≤ c, proved
Map.insertWith
  time O(log2 n), n = m.size, when compare costs ≤ c, f costs ≤ c, proved
```

`bound_line` (`crates/driver/src/cost_bounds.rs`) already strips the statement's Pis; it
learns to read a Pi pair "cost function, then `∀ … => p … ≤ e`" as a `when` item, and to
strip the trailing `Time` from the name. Fixed parameters keep "with `fTime = x => k`". The
theorem's own doc comment can then be one sentence or nothing: the statement says it.

### 3.5 What it elaborates to

Still a plain `Cost.O` term under Pis, as an implicit parameter already makes it. For the
`Set.fromList` target, under the theorem's `∀ (c: Nat)`:

```
∀ [k: Type] [auto ord: Ord k] (compareTime: k → k → Nat)
  (_: ∀ (a b: k) => compareTime a b ≤ c) =>
  Cost.O (xs => let n := xs.length; n * Nat.log2 n)
         (xs => Set.fromList.time xs compareTime)
```

- Order: `f.time`'s implicits and `auto`s, then for each `costs` item in the order
  written, the cost function and its hypothesis. Applied to those, the result is `Cost.O g
  t` and every `Cost.*` lemma applies.
- In `cost.rs` a bounded cost parameter is handled as a fixed one whose value is the
  outer variable, so the domain, the pairs and the `let`s don't change [inferred from
  `bounded`].
- The cost parameter's type may mention the implicits (`k`) but not the open arguments;
  the existing dependency refusal covers it.
- A proof takes the two extra arguments first: `compareTime cheap => Cost.ofLe _ _ … (xs
  => …)`.
- No kernel change, and no new std definition.

### 3.6 Errors

All `E-COST-BOUND` unless said, each with the function's name and a suggested rewrite.

| Case | Message (gist) |
|---|---|
| `auto` parameter after an explicit one | "only its leading parameters may be implicit or `auto`" (today's message, reworded) |
| `x costs ≤ e`, no parameter `xTime` | "`Set.size.time` has no cost for `compare`: it never calls it" and, where there are some, "its costs are: `f`, `compare`" |
| `xTime`'s type doesn't end in `Nat` | "`xTime` isn't a cost: its type is `…`" |
| `x costs ≤ e` and `xTime := …` together | "the cost of `x` is stated twice" |
| `e` mentions an argument of the function (`key.length`) | `E-UNKNOWN-NAME`, with the note "a cost after `costs ≤` is one number for every call; for a cost that depends on the arguments, use the function's `…AtMost` lemma" |
| `e` is an unbound `c` | `E-UNKNOWN-NAME`, with the note "take it as a parameter of the theorem: `theorem name ∀ (c: Nat): …`" |
| `costs` followed by anything but `≤` | `E-PARSE`: "after `costs` write `≤` and a number: `compare costs ≤ c`" |
| A cost parameter neither fixed, bounded, nor mentioned in the bound or a size | a warning, `W-COST-UNBOUNDED`: "this bound must hold whatever `compare` costs; say `where compare costs ≤ c`". A warning, not an error: the statement is true for a function that never calls it, and `O (xs.sumBy fTime + n)` (`List.mapTimeBound`) mentions it and stays silent. |

The last one is the mistake a newcomer will make first: leaving the clause off gives a
statement that elaborates and can't be proved.

### 3.7 The two formatters

The Rust formatter prints a `costs` item as written, in the `where` list. The self-hosted
formatter (`tools/fmt`) already refuses a file with `where` after a statement
(docs/syntax.md) [checked], so its behaviour and proofs don't change, and nothing moves
into or out of a slice.

## 4. Recommendation

A1, B1 written as S1, C1, with the hover line of §3.4: `auto` parameters generalised, the
cost of an argument stated as `compare costs ≤ c` and elaborated to a hypothesis, the
`…AtMost` lemmas left alone. SW-5710 (monotonicity) is then not needed for the `O`
theorems and can be closed as superseded when stage 3 merges.

## 5. Which statements change

None gets weaker. With B1, the new statement gives the old one by taking `compareTime :=
a b => c` and `Nat.leRefl c` for the hypothesis; the old doesn't give the new without
monotonicity.

| Theorem | Change |
|---|---|
| `Set.containsTimeBound`, `Set.insertTimeBound`, `Set.fromListTimeBound` | **stronger**: any comparison costing at most `c` |
| `Bag.fromListTimeBound` | **stronger**, the same way |
| `List.sortWithTimeBound` | **stronger**: `le costs ≤ k` for `leTime := x y => k`. Its bound could also become `n * log2 n` (from `n * (n.log2 + 1)`, by `Cost.logLinearOfSucc`): the same class, so the same theorem up to `Cost.trans`. |
| `Map.*` `O` theorems, `Bag.addTimeBound` | new |
| Every `…TimeAtMost` lemma, every `@[time]` declaration, the sugar theorems without cost parameters | unchanged |

The proofs: each of the five swaps `(a b => c) c (… => Nat.leRefl c)` for `compareTime c
cheap` in its one call of an `…AtMost` lemma [checked for the four in `Set/Time.sw` and
`Bag/Time.sw`; `sortWith`'s not read]. The sugar's terms differ from the hand-written ones
(`let`s of projections for `args.fst`), so hashes change and `Cost.ofLe`'s function
argument may need `let (set, key) := args` dropped; meaning doesn't.

## 6. Decisions for Matt

**D3934: write a cost assumption as `compare costs ≤ c`? [rec: yes]**
The problem: a bound on `Set.fromList` has to say what a comparison costs, and today that
is an argument, `(a b => c)`, meaning "exactly c". The change: an item after `where`,
`compare costs ≤ c`, meaning "each call costs at most c", which becomes a hypothesis of the
theorem. What it should do: the theorem reads aloud, hover says "when compare costs ≤ c",
and five std theorems get stronger. The alternatives are `compareTime ≤ c` (no new word,
shows the plumbing) and `compare costs O (1)` (textbook, but a second meaning for `O`; can
be added later as shorthand).

**D3935: leave the exact `…AtMost` lemmas without sugar? [rec: yes]**
The problem: `Map.getTimeAtMost` and its like are dense too. The change proposed is none:
the same `where` sugar on them would turn their per-key hypothesis into one over all pairs
of keys, a weaker theorem (it loses `Text` keys), and they are the internal layer by
D3876. They get doc lines pointing to their `O` theorems instead. What it should do: a
reader meets the `O` theorem first, in hover, and only someone writing a cost proof opens
the exact one.

Not for Matt (the orchestrator's or the lane's): generalising `auto` (it restates what the
hand-written theorems say), the hover wording, the warning, the Map theorems' names.

## 7. Stages

Estimates are agent time, from similar lanes (SW-5728 was filed at 45 min; the `where`
sugar's own stage was one lane).

| Stage | Work | Model | Estimate |
|---|---|---|---|
| 1 (SW-5728) | `auto` parameters in the statement form (A1); the reworded error; hover recognises them (no change expected: it strips every Pi); two example files, accept and reject; docs/syntax.md. Converts nothing in std yet. | Opus (elaborator, syntax) | 30 min |
| 2 | `x costs ≤ e`: parser and lowering (`crates/syntax/src/lower/definitions.rs`), `cost.rs`, the errors and the warning of §3.6 each with an example, the Rust formatter, the hover line, docs/syntax.md and the guide's time-bounds page, `cost-pilot`'s `mapLinear` as the worked example. Waits for D3934. | Opus | 60 min |
| 3 | Std: rewrite the five theorems of §5, add the Map and Bag ones of §2, doc lines on the `…AtMost` lemmas, drop the "written out" comments in `Set/Time.sw` and `Bag/Time.sw`; close SW-5710. Checks: `check --std` of `Set/Time.sw`, `Bag/Time.sw`, `List/SortTime.sw`, `Map/Map.sw`; the orchestrator's review confirms each rewritten statement implies the old one. | Sonnet | 45 min |

Stage 1 is useful alone (a program's generic helper can be bounded) and doesn't wait for
D3934. Stage 3 touches no proof outside std: no AoC file names the five theorems
[inferred: they aren't usable by a caller today].

## 8. Risks

- **`auto` generalisation and instance arguments in the call.** The sugar applies `f.time`
  to its implicits by hand; with an `auto` it must pass the bound dictionary, not start a
  search. Small, but it is the part of stage 1 not read in detail.
- **The hypothesis shape is fixed by the sugar.** A caller with a per-key bound only can't
  use the `O` theorem; that is by design (§3.2) and the `…AtMost` lemma is there.
- **`W-COST-UNBOUNDED` on existing code.** `List.mapTimeBound` and `List.anyTimeBound`
  mention their cost and stay silent; any other open cost parameter in the repo would
  start warning. Stage 2 greps for them.
- **Name clash.** A function with a real parameter `compareTime` that isn't a cost: the
  type check of §3.6 catches the non-`Nat` case; a `Nat`-valued one would be bounded as
  asked, which is still a true reading.

## 9. Findings

- `Map` has no `O` theorems at all, so hover on `Map.get` shows no time line (stage 3
  adds them).
- The names `Map.getTimeBound` (a `@[time]` declaration) and `Set.containsTimeBound` (an
  `O` theorem) use `TimeBound` for two different things (§2).
- `List.sortWithTimeBound` states `n * (n.log2 + 1)` where the Set theorems state `n *
  log2 n`; one spelling across std would read better (§5).
