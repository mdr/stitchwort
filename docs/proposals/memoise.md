# Proposal: memoising a function (SW-6593)

**Status:** design note, 11 December 2026 (Fable paper lane), waiting for Matt's decisions
(D4047 to D4050). Builds on [compute-once.md](compute-once.md) (SW-2014, D2880 to D2885, still
unanswered) and [constant-hoisting.md](constant-hoisting.md). Labels: **[measured]** by a probe
run for this note with the release binary at `fda3d4c47`; **[read]** seen in the code;
**[inferred]** worked out, not run. Nothing in the compiler or std was changed.

## 0. Summary

**The problem.** A function stored in a record or passed to a loop is called again and again
on the same few arguments, and each call does the work again. In AoC 2026 day 9 the constraint
problem's `values` was `position => Among (board.getCandidateShapes position)`
(`aoc/src/Aoc/Year2026/Day09/Day09.sw:91`). The solver's store reads `values` on every
`candidates`, `count` and `allows` call until a variable is narrowed
(`aoc/src/Aoc/Common/Constraints.sw:95-120`) **[read]**, so 73.5% of part 1's 16 s was
`getCandidateShapes` running again (the AoC session's native profile). Nothing warned.

**The change.** Three parts, the first one small:

1. **A std function that fills a table once**: `Function.memoiseOn keys f` builds
   `Map.fromKeys keys f` and returns a function that reads it (and calls `f` for a key outside
   `keys`). Std proves `Function.memoiseOn keys f = f`, so every theorem about `f` carries over
   by one rewrite. `Function.memoise f` does the same over every value of a `Finite` type.
   No compiler, kernel or runtime change.
2. **A std cache that fills as it goes**, for when the keys aren't known up front (dynamic
   programming): `Memo f`, an ordinary value holding a `Map` and a proof that every entry is
   `f` of its key, passed along like any state, with a `Fail`-style ability over it so
   recursive code doesn't thread it by hand. Also std only.
3. **No hidden cache in the runtimes**: no `@[memo]` attribute, no cache keyed on identity,
   no shared lazy cells for this purpose. This confirms compute-once's D2885.

**What it should do.** The probe (§2): a function costing 20,000 steps, called 2,000 times on
10 distinct arguments, went from 8.29 s to 0.25 s on the machine, 0.73 s to 0.25 s native and
2.03 s to 0.30 s in JS **[measured]**; the two equality theorems checked as written. Day 9
becomes one word at the call site instead of a hand-built map, and the solver can do it for
every problem (§6, finding 1).

## 1. What a memo must be here

Four facts about Stitchwort fix most of the design:

- **Proofs see the plain function.** A memoised `f` must be equal to `f`, by a theorem or by
  definition, or every lemma about `f` has to be proved twice.
- **Pure and strict.** There is no mutable cell a user can reach, and no shared thunk: a `let`
  is computed once where it's written, a top-level constant once when first used, a call every
  time (compute-once §2). `Stream.Cells`' `Unit → Cells a` is a plain function, recomputed on
  each call **[read, `std/Stream/Base.sw`]**. So "remember the answer" has to live in a value
  somebody holds.
- **In-place reuse.** A uniquely held value is overwritten (`prims.rs:951`, `unshared`), so an
  address isn't a name for a value. That is why compute-once ruled out identity-keyed caches
  (design D), and it also means a cache that holds its keys and results makes them shared, so a
  later in-place update of one copies.
- **Costs are stated.** `f.time` is derived from the checked body: one per call plus the
  calls it makes; a function parameter gets a cost parameter; a function taken from data is
  refused (`crates/elab/src/time.rs:1-45`) **[read]**. A hidden cache would make the true
  count depend on the run's history, which no derived `.time` could state.

## 2. Part 1: tabulate over known keys (recommended, std only)

```stitchwort
def Function.memoiseOn [auto ord: Ord k] (keys: Set k) (f: k → v): k → v :=
  let table := Map.fromKeys keys f
  key => match table.get key with
    | Some value => value
    | None => f key

theorem Function.memoiseOnIs ∀ [auto ord: Ord k] (keys: Set k) (f: k → v) (key: k):
    Function.memoiseOn keys f key = f key :=
  rewrite Map.getFromKeys keys f key then match c: key ∈ keys with | True | False => byComputing

theorem Function.memoiseOnSame ∀ [auto ord: Ord k] (keys: Set k) (f: k → v):
    Function.memoiseOn keys f = f := Function.ext (Function.memoiseOnIs keys f)
```

All three checked in the probe under the name `cachedOn` **[measured]**; `Map.getFromKeys`
(`std/Set/Spec.sw:55`) and `Function.ext` (`std/Function/Function.sw:19`) exist. Day 9 reads
`values = Function.memoiseOn unobstructedPositions (position => Among (…))`.

- **Kernel and proofs.** An ordinary definition; equal to `f` as a function (propositionally,
  through `Function.ext`, whose only axiom is `Quot.sound`), not by `byComputing`: the kernel
  can't see through `Map.get` on unknown keys. A proof rewrites with `memoiseOnSame` once and
  is then about `f`. Proofs by computing on concrete data should rewrite first, or the checker
  builds the table.
- **Steps and `.time`.** Building costs each key's `f` once plus the map's build; a read costs
  a `Map.get`, bounded by `Map.getTimeAtMost` (`std/Map/Map.sw:2868`), or `f`'s own cost for
  a key outside `keys`. Fixed by the program text, the same on every run. Two std lemmas
  state it (build time, read time). Today a call of `store.values` has no derived time at
  all, since it is a function from data **[read; not run]**; a store holding the *table*
  (a `Map`, data) could have one, which is a reason for the solver to keep a map (§6).
- **Hashes.** A new std definition with its own hash; a caller's hash changes when it starts
  using it. Nothing is hidden from hashing, and no cache key changes.
- **Runtimes, reuse, memory.** Nothing new in any runtime; the probe ran on all three. The
  table lives as long as the returned function, and holds one result per key: visible in the
  source, sized by `keys`. Results read from it are shared with it, so an in-place update of
  one copies; a caller wanting to mutate should take the value out of a `Map` it owns instead.
- **For a `Finite` key or a range.** `Function.memoise [Finite k] [Ord k] f :=
  Function.memoiseOn Finite.all.toSet f` (`std/core/Finite.sw:42`), total with no fallback
  ever taken. For `Nat` below a bound, `Array.tabulate n f` (`std/Array/Array.sw:57`) gives
  O(1) reads; a `memoiseBelow n f` over it is the same three declarations.

**Two traps the probe found [measured].** (a) Written with `(table.get key).getOrElse (f
key)` it saved nothing: the language is strict, so the fallback `f key` ran on every call.
Std's version uses the `match`; the guide should say it. (b) The table belongs to the
*function value*. Passed as an argument or stored in a field it is built once; written fully
applied inside a loop, `acc + Function.memoiseOn keys slow (i % 10)`, it is rebuilt per call
and ran 10× *slower* than no memo (89.9 s against 8.29 s on the machine). That is the
language's rule (a call is a call), but it needs a lint: `memoiseOn` applied to all three
arguments at once (`L-MEMO-APPLIED`).

## 3. Part 2: a cache that fills as it goes (std only, second stage)

When the keys depend on the run (a recursion over subproblems), tabulating up front isn't
possible. The pure answer is a value that carries the cache:

```stitchwort
type Memo (k v: Type) [auto ord: Ord k] (f: k → v) = {
  seen: Map k v,
  sound: ∀ (key: k) (value: v) => seen.get key = Some value → value = f key
}
def Memo.read (memo: Memo k v f) (key: k): (v, Memo k v f)   -- looks up, or computes and inserts
theorem Memo.readIs: (memo.read key).fst = f key
```

`f` is in the type, so a cache can't be read with the wrong function, and `sound` is a proof,
erased at run time. Held uniquely, each insert updates the map in place. For a recursive
function the step takes the recursion as an ability (`Recall k v`, one operation `recall`),
and `Memo.run` handles it with the cache as state, as `State` does (`std/State/State.sw`);
its theorem says the result equals the plain recursion. This is what Lean users write
(`StateM` over a `HashMap`, with the equality proved by hand), and the shape Roc's sketch ended at (§5).

- **Steps and `.time`.** Deterministic. The uncached `f.time` stays an upper bound for each
  read's worth of work. The useful bound ("each distinct key once, plus a lookup per read")
  is an amortised statement over the whole run, proved against the `Memo`'s contents; std
  gives that lemma for `Memo.run`. Abilities under `.time` are the open part: I haven't
  checked that a handler's cost derives **[not checked]**; if it doesn't, stage 2 states the
  bound for the state-passing form only.
- **Memory.** The cache lives as long as the `Memo` value: the user sees it and drops it.
- **Kernel, hashes, runtimes.** Ordinary definitions; nothing new.

Not designed here in detail: the recursion's termination (the user's function still needs its
own measure), and an `Array`-backed `Memo` for dense `Nat` keys. A stage 2 lane starts with a
one-day pilot on a real DP day before std's API is fixed (the proof-tools lesson of 21 Nov).

## 4. What needs the compiler or runtimes, and why not

| Idea | Verdict |
| --- | --- |
| `@[memo]` on a definition, cache keyed on **identity** | No: wrong answers under reuse (compute-once §3.4). Roc's designers hit the same flaw in their own sketch (§5). |
| `@[memo]`, cache keyed on the argument's **contents** (needs `Ord`) | No. A global table nobody holds: it lives for the whole run, shares every key and result (reuse copies), makes step counts depend on earlier calls so no `.time` is true of it, and needs a mutable table in three runtimes. For day 9 the key would include the whole `Board`. |
| **Lazy values with sharing** (`Lazy a`, a write-once cell; Lean's `Thunk`, OCaml's `Lazy.t`) | Not for this. A `Map k (Lazy v)` would give "pay only for keys read", but it is a new mutable value form in three runtimes and the same history-dependent costs. It is compute-once's D2882 (eager or lazy computed fields) again; decide it there. |
| **Compiler-made tables** (the compiler tabulates a lambda it sees called repeatedly) | No: the compiler doesn't know the key set, and guessing trades time for memory invisibly (the full-laziness leak, compute-once §3.3). |
| **`computed` fields** (compute-once B) | Yes, as already proposed: see §5. |
| A **profiler line** naming a function called many times on few distinct values (compute-once stage 0b, unbuilt) | Yes: it would have named `getCandidateShapes` directly. |

## 5. Relation to computed fields, and other systems

**Complement, neither replaces the other.** A computed field is "compute a value that depends
only on a record, once, when the record is built" and makes `rules.table` cheap everywhere the
record goes. `memoiseOn` is "compute a function on these keys, once, here". With both, the
natural form of day 9's fix is a problem type that owns its table: `computed table: Map v
(Values d) := Map.fromKeys variables values`. Part 1 needs none of D2880 to D2885 and can go
first. D2885 (no user `implemented_by`, no identity cache) is the same decision as this
note's part 3 and should be answered with D4049; D2882 is the lazy-cell question of §4. The
others are independent of this note.

| System | What it does | Source |
| --- | --- | --- |
| Lean 4 | `Thunk`: the logic sees a function from `Unit`, the runtime caches the value. `@[implemented_by]` swaps compiled code, unchecked. `computed_fields` store a function's value in the constructor (compute-once B). Memoising a function is done by hand: `StateM` over a `HashMap`, or `IO.Ref`, with any equality proof the user's. | [Reference: Lazy Computations](https://lean-lang.org/doc/reference/4.34.0/Basic-Types/Lazy-Computations/), [ImplementedByAttr](https://lean-lang.org/doc/api/Lean/Compiler/ImplementedByAttr.html), [ComputedFields](https://lean-lang.org/doc/api/Lean/Elab/ComputedFields.html), [cookbook: StateM memo](https://leanprover-cookbook.github.io/lean-metaprogramming-recipes/Maintaining-State/State-Monad___-Remembering-Computations/) |
| Haskell | Laziness shares a constant: `memoized_fib = (map fib [0 ..] !!)` keeps its list as a CAF, though whether it's shared depends on how GHC compiles it. `Data.MemoTrie`'s `memo` builds a lazy trie over the whole key type (`HasTrie`): tabulation made affordable by laziness. Neither frees the table. | [Haskell wiki: Memoization](https://wiki.haskell.org/Memoization), [MemoTrie](https://hackage.haskell.org/package/MemoTrie/docs/Data-MemoTrie.html), [haskell-cafe, 2013](https://mail.haskell.org/pipermail/haskell-cafe/2013-July/109386.html) |
| OCaml | `Lazy.force` computes once and returns the same value after. The usual `memo` is a closure over a mutable `Hashtbl` (from memory; unverified). Mutation is free there, proofs aren't. | [Stdlib.Lazy](https://ocaml.org/p/ocaml-base-compiler/4.14.4/stdlib/Stdlib/Lazy/index.html) |
| Koka | `fip`/`fbip` promise in-place reuse for unique values, like our reuse. No memo primitive that I found; a cache is state threaded by a handler or a local `var` (unverified). | [FP²: Fully in-Place Functional Programming](https://www.microsoft.com/en-us/research/publication/fp2-fully-in-place-functional-programming/) |
| Roc | No mutation and no reference equality. A 2022 sketch of a `Memo` builtin compared arguments by reference; its author then noted a refcount-1 argument mutated in place would give false hits, and moved to structural equality with the cache as an explicit value (`Memo.run` returns the new `Memo`). Nothing shipped in that thread. | [Roc Zulip: memoization builtin](https://roc-lang.github.io/zulip-export/stream/304641-ideas/topic/memoization.20builtin.html) |

The pattern: languages with mutation hide the cache; languages with reuse and no mutation
(Roc) or with proofs (Lean) make it a value. Parts 1 and 2 are that, with the equality proved
once in std instead of by each user.

## 6. Findings and implementation outline

1. **The solver should tabulate for everyone.** `ConstraintProblem.store`
   (`Constraints.sw:173`) already calls `problem.values` on every variable once to count
   sizes, then stores the function. Storing `Function.memoiseOn variables problem.values` (or
   the map itself) fixes every problem, not just day 9, and `Store.WellFormed`'s proofs
   transfer by `memoiseOnSame` **[inferred]**.
2. **Day 9 on this branch still has the plain lambda** (`Day09.sw:91`, `:202`); the
   `Map.fromKeys` fix is in the AoC session's tree.
3. `L-MEMO-APPLIED` and the strict `getOrElse` note (§2).

Sizes in agent time, from similar std and solver lanes (the probe's three declarations took
about five minutes to write and check):

| Stage | Work | Model, size |
| --- | --- | --- |
| 1a | `Function.memoiseOn`, `memoise`, `memoiseBelow`, their equality and time lemmas, guide section "Remembering a function's answers", `syntax.md` not needed | Sonnet, 30 min |
| 1b | Solver: tabulate in `ConstraintProblem.store`, proofs moved over; day 9 uses the plain lambda again | Sonnet, 40 min |
| 1c | Lint `L-MEMO-APPLIED`, swept over aoc, std, rogue, tools/fmt | DeepSeek, 30 min |
| 2a | Pilot: one DP day by hand with a `Memo`, measured against its current form | Opus, 45 min |
| 2b | `Memo`, `Recall`, `Memo.run`, equality and amortised-cost lemmas, guide | Opus, 90 min |

## 7. Questions for Matt

- **D4047: Add a std function that fills a table once and is proved equal to the function it
  wraps (`Function.memoiseOn keys f`, plus `Function.memoise f` for a `Finite` type), as the
  first answer to "this function keeps being called on the same arguments"?** [rec: yes. It
  is three small declarations, needs no compiler change, ran 3 to 33 times faster in the
  probe, and proofs carry over with one rewrite.]
- **D4048: The names: `memoiseOn` / `memoise` / `memoiseBelow`, rather than `tabulate` or
  `cachedOn`?** [rec: `memoise…`. It is the word people search for; `tabulate` already
  means "build an array" in `Array.tabulate`.]
- **D4049: Rule out a cache hidden in the runtimes (an `@[memo]` attribute, by identity or by
  contents), and answer compute-once's D2885 with it?** [rec: yes to both. A hidden cache
  either gives wrong answers under in-place updates or lives for the whole run, and it makes
  the stated step counts untrue. The cache should be a value you can see.]
- **D4050: After part 1, build the fill-as-you-go cache (`Memo f` with its ability) in std,
  starting with a one-day pilot on a dynamic-programming day?** [rec: yes, pilot first, and
  only build the std API if the pilot reads better than the day's current code.]

Compute-once's D2880 to D2884 (computed fields, their syntax, eager or lazy, hoisting,
hashes) don't block D4047 or D4048. They are worth answering in the same sitting, since
computed fields are the other half of the same wish and D2882 settles the lazy-cell question
this note leaves with it.
