# Derived declarations linear in the constructors (SW-7293)

A follow-up to [derived-equality.md](derived-equality.md) §5.6, which
called the rebuild linear: its proofs are, but three families of helper
declarations under them are not. This note says how to make every derived
declaration's total size linear in the number of constructors, with every
derived declaration keeping its statement. It is a new note rather than a
section of derived-equality.md because that note describes stages already
built; §5.6 should get a one-line pointer here when stage 1 lands.

## 1. In plain words

A data type with many constructors derives `==` and `<`. To compare two
values the derived code reads a field of the second value once it knows
which constructor that value is. Today every such field reader is a `case`
with one arm for every constructor, and the arms for the wrong constructors
each carry a small proof that they can't happen. A type with 400
constructors of 3 fields has 1,200 readers of 400 arms: 480,000 arms, most of
the 8.3 M term nodes, and 18.5 s to check.

The change: one shared reader per type, `get k s` ("field `k` of `s`,
whatever constructor it is"), whose result type is computed from the
constructor's number, and each old reader becomes a one-line cast of `get`
along the fact that `s` is the right constructor. Nothing is refuted any
more, because the cast is typed by the constructor number itself. Sizes
become linear; the predicted 400-constructor check is about 6.5 s
[estimated], with every derived statement unchanged.

## 2. What is quadratic today [measured, SW-7285]

From docs/performance/log.md, SW-7285 (`type Node` of n constructors
`K (a: Nat) (b: Text) (c: List Node)`, `==` only, body nodes per family):

| family | declarations | arms each | nodes per arm | at 100 | at 200 |
|---|---|---|---|---|---|
| `T.%C%k%at` (`derive_at_in`) | 3n | n | 13.3 | 397,200 | 1,594,400 |
| `T.%C%k` (`derive_field_in`) | 3n | n | 1.0 | 30,900 | 121,800 |
| `T.%C%pack` (`derive_tuple_in`) | n | n | 1.1 | 10,700 | 41,400 |
| everything else (`%sameIff`, `%same`, `%view`, `%eta`, …) | O(n) | | | ~80,000 | ~160,000 |

The structural estimate for an `at` arm: `absurd {A} (Nat.equalFalse other
c byComputing h)` is `App(App_icit(Def, A), App(App(App(App(Def, Nat),
Nat), Refl), Var))`, 13 to 14 nodes with `A` one or two: it matches the
measured 13.3. The other two families have one-node arms (`Var`).

Fitting nodes = L·n + Q·n² to the measured runs (all derivers, 3 fields,
SW-7079 and SW-7285):

| quantity | 100 | 200 | 400 measured | fit L, Q | fit at 400 |
|---|---|---|---|---|---|
| nodes, all derivers | 687 K | 2,291 K | 8,260 K | 2,291 n + 45.8 n² | 8,250 K |
| nodes, `==` only | 528 K | 1,935 K | | 890 n + 43.9 n² | |
| kernel steps, all | 18.4 M | 47.8 M | 139.9 M | 129 K n + 550 n² | 139.6 M |
| elaboration ms | 1,123 | 2,651 | 5,997 | 9.2 n + 0.020 n² | 6,900 |

The fits reproduce the 400 run from the 100 and 200 runs, so the model is
good enough to predict with. Q = 45.8 nodes per n² is 3 fields × (13.3 +
1.0) + 1.1 = 44.0 from the three families, plus about 1.9 that `<` adds
(`<` alone minus `==` alone grows 2.24x per doubling; its source is not
identified, and the guard test below will show whether it survives). The
quadratic steps, 550 per n² (183 per arm), are the kernel checking each
refutation arm: evaluating `Nat.equalFalse`'s type at two numbers and
`absurd`'s at `A`. Steps were never run-time steps: a run takes only the
matching arm.

## 3. What the kernel offers [checked, docs/core.md]

- `Case(x, D, branches)` needs exactly one branch per constructor, in order
  (`E-NONEXHAUSTIVE`). There is no default branch on a data type, so any
  declaration that matches `s: T` has n arms. A reader per field that
  matches `s` is n² in total, however small its arms are.
- `NumCase(x, arms, default)` matches a `Nat` variable against numbers with a
  default, and its arms are found by binary search
  (`crates/core/src/value.rs`, `binary_search_by`). A `NumCase` may stand
  wherever a `Case` may, so in a `Case`'s branch too.
- **Rule K** (core.md, "Rules K and S"): a `J P d p` whose result is data is
  `d` whenever `p`'s ends are convertible, whatever `p` is. So a cast along
  `h: T.%tag s = c` computes as soon as `s` is a constructor, with no
  refutation and without looking at `h`.
- A definition whose tree has a `NumCase` is one of the conversion limits
  (G8): a stuck call of it is compared by its arguments only. With numbers
  for arguments it computes normally.

So "one match on `s` per type, typed by the tag" is possible without any
kernel change: a type family indexed by the tag, a single getter, and casts.
A kernel `Case` with a default arm would not help on its own: the default
branch would still have to refute `T.%tag s = c` without knowing which
constructor `s` is.

## 4. Options

Notation: n constructors, f fields each (F = Σ fields in general), sizes in
kernel term nodes.

### 4.1 A shared refutation helper (constant factor)

Replace each refutation arm by a call of one helper. The helper can't
compute `Nat.equalFalse other c byComputing` for variable numbers, so the
arm still carries both numbers and the `byComputing`: about 8 to 9 nodes
instead of 13.3 (SW-7285 estimated a third off). Nodes at 400×3: 8.26 M →
about 6.2 M; steps per arm barely change (each is still checked). Still n².
Risk: none to speak of. Not enough.

### 4.2 One tuple-valued `at` per constructor (constant factor, up to f)

`T.%C%at : (s: T) -> T.%tag s = c -> Pair A0 (Pair A1 A2)` through `%pack`'s
tuple type; each field's `at` a projection. n² arms instead of f·n², but
each refutation now carries the tuple type, so about 2x on `at` at f = 3:
8.26 M → about 4.5 M. `Pair` is not dependent, so constructors with proof
fields (whose types mention earlier fields) still need per-field `at`s, or
a dependent pair the core doesn't have. Still n².

### 4.3 A tag-indexed field family and one getter (linear) — recommended

For each member `T` (a root, or a container under its prefix `T.%m1%`) with
two constructors or more, built as kernel terms like `at` and `view` today:

```text
-- The type of data field k of constructor t; Nat elsewhere.
T.%F : [params] -> (t: Nat) -> (k: Nat) -> Type
T.%F t k = NumCase t
  | 0 => NumCase k | 0 => A00 | 1 => A01 | … | _ => Nat
  | 1 => NumCase k | 0 => A10 | …            | _ => Nat
  …
  | _ => Nat

-- Data field k of s, whatever its constructor; 0 where there is none.
T.%get : [params] -> (k: Nat) -> (s: T params) -> T.%F (T.%tag s) k
T.%get k (C_c x0 … xm) = NumCase k | 0 => x0 | … | m => xm | _ => 0
   -- one Case on s, n branches, each a NumCase over that constructor's data fields

-- Unchanged statement; the body is a cast, nothing is refuted.
T.%C%k%at : [params] -> (s: T params) -> T.%tag s = c -> A_ck
T.%C%k%at s h = J (y _ => T.%F y k) (T.%get k s) h
```

Checking `at`: the cast's type is `T.%F c k`, which computes (two binary
searches) to `A_ck`. Running it, or converting it, on `s = C_c x…`: rule K
sees `T.%tag (C_c x…) ≡ c`, the cast is `T.%get k (C_c x…)`, which is
`x_k`. So `at (C_c x…) h ≡ x_k` exactly as today, and everything built on
`at` (`view`, `eta`, `etaAt`, `%sameIff`, derived `Ord`'s `equal`, `flip`,
`trans`) checks unchanged. On a variable `s` the cast is stuck, compared by
its ends, motive and base and never by its proof, as today's stuck `case`
was compared without looking at `h`.

**Proof fields.** A proof field's type mentions earlier data fields, so it
can't be a function of the tag alone. It gets its own family, indexed by
the tag and by `s` and `h`, whose arms state the type over the data `at`s:

```text
T.%PF : [params] -> (t: Nat) -> (k: Nat) -> (s: T params) -> T.%tag s = t -> Prop
T.%PF t k s h = NumCase t | c => NumCase k | k => T.%C%P%k params (C%0%at s h) … | _ => Unit
                          | _ => Unit
T.%getP : [params] -> (k: Nat) -> (s: T params) -> T.%PF (T.%tag s) k s byComputing
T.%getP k (C_c x… p…) = NumCase k | k => p_k | _ => Trivial

T.%C%k%at s h = J (y q => T.%PF y k s q) (T.%getP k s) h   -- a J into Prop
```

In `getP`'s branch for `C_c x…`, the goal `T.%PF c k (C_c x…) byComputing`
computes to `T.%C%P%k params (C%0%at (C_c x…) _) …`, which is `P x…`
because each data `at` computes on a constructor. Only types with a proof
field get `PF` and `getP`.

**The two other families**, keeping their statements:

```text
T.%C%k default s   = T.%C%k%sel default s (T.%tag s) byComputing
T.%C%k%sel : [params] -> A_ck -> (s: T params) -> (t: Nat) -> T.%tag s = t -> A_ck
T.%C%k%sel d s t h = NumCase t | c => J (y _ => T.%F y k) (T.%get k s) h | _ => d

T.%C%pack default r = T.%C%packSel default r (T.%tag r) byComputing
T.%C%packSel d r t h = NumCase t | c => MkPair (cast of get 0 r) (MkPair …) | _ => d
```

One-arm `NumCase`s: O(1) per field and O(f) per constructor. On a
constructor they compute to exactly today's values (the field, or
`default`), so `%same`, derived `Ord`'s `%fields` and the `Pair.decMk`
proofs check unchanged.

**Universes.** `T.%F` returns types of one universe, and there's no
cumulativity, so data fields in different universes need one family per
level used (in practice one, `Type`). Its default type at `Type 0` is
`Nat` (value `0`); at `Type i`, i ≥ 1, `Type (i-1)` (value `Prop` for i = 1,
`Type (i-2)` above). An implementation detail for the lane.

**Probe [checked].** A hand-written three-constructor type with a proof
field (`B (n: Nat) (ok: n + 0 = n)`), with `tag`, `F`, `get`, `PF`, `getP`,
the `at`s as casts, `view` over them, `eta` by `byComputing` in each
constructor, and `at1A (A a b) h = b` by `byComputing`, checks with the main
checkout's release binary (`check --no-cache`, no errors). That covers the
three things the design rests on: a `NumCase` definition into `Type`,
`get`'s nested `Case`/`NumCase` typed by the family, and rule K computing
the casts so `eta` holds by computing.

**Sizes [estimated from the structure].** Per constructor with f = 3: `F`
about 6 nodes, `get` 5, three `at`s about 25 each (type 10, body 15 with
the cast's ends annotation), three `%C%k` and `sel` about 40 a pair, `pack`
and `packSel` about 85. About 290 new nodes per constructor, against the
45.8 n² removed and about 60 n of today's per-declaration types for the
same families:

| | today 100 | today 200 | today 400 | linear 100 | linear 200 | linear 400 |
|---|---|---|---|---|---|---|
| nodes, all derivers | 687 K | 2,291 K | 8,260 K | 252 K | 504 K | about 1.0 M |
| nodes, `==` only | 528 K | 1,935 K | | 112 K | 224 K | |
| kernel steps, all | 18.4 M | 47.8 M | 139.9 M | 13.5 M | 27 M | about 54 M |

Steps assume a few thousand per constructor for checking the new
declarations (two binary searches and a cast per `at`), on top of today's
linear 129 K, which is the elaboration and checking of `%sameIff` and the
`Ord` laws per constructor and is untouched.

**Checking time.** Kernel time follows steps, at a cost per step that rose
with the node count (30 ms per M steps at 0.44 M nodes, 83 at 8.26 M); at
about 1 M nodes, about 35 ms: kernel about 1.9 s at 400×3 (11.7 s today).
Elaboration's linear part is 9.2 ms per constructor, 3.7 s at 400 (6.0 s
today; its quadratic part, zonk and `define_group` over the big terms,
goes with them). With about 0.8 s outside both: **about 6.5 s for 400
constructors × 3 fields, range 5.5 to 8 s [estimated], against 18.5 s
today**, and 2.4 s → about 1.5 s at 100. That meets SW-7079's target (400
constructors under 8 s).

**Run time.** Reading a field of the second value in a derived `==` or `<`
was one `case`; it becomes the tag's `case`, a one-arm `NumCase`, a cast
(free: `byComputing` at the call, erased in JS) and `get`'s `case` and
`NumCase`: about four dispatches instead of one, on the field reads only
[estimated]. Results are unchanged. Stage 1 measures it (below); if it
matters, `%C%k` can stay a full `case` (one node per arm, 480 K nodes at
400×3, still a 5x cut overall) while `at` and `pack` go linear.

**derive.rs.** `derive_at_in` loses its refutation arms and the
`VoidAbsurd`/`VoidImpossible`/`NatNeq` lookups; new `derive_family_in`
(`F`, `get`, and `PF`/`getP` when there are proof fields), called from
`derive_rebuild` before the `at`s; `derive_field_in` and `derive_tuple_in`'s
`pack` become a cast plus a `sel` with one arm. `derive_view_in`,
`eta_source` and every source generator (`eq_source`, `ord_source`) are
untouched. `derive_rebuild`'s doc gets the new shape. Container members
(`T.%m1%…`) use the same code with the container's constructors, as now.

**Hashes.** Every derived `at`, `%C%k`, `%pack` and everything that
mentions them (the instances, `%sameIff`, …) get new hashes; the
hash-stability snapshots are re-recorded. Migration cost doesn't count
(D2303).

**Risks.**

1. *Stuck forms change.* Today `at s h` on a variable `s` is a call that
   opens by tree (a `case` on `s`); now it is a stuck cast. Derived proofs
   only use `at` on values that `etaAt` turns into constructors, and two
   stuck casts compare by ends, motive and base, so nothing should notice,
   but the elaborator's folding (`unify/fold.rs`, the `%b0 := T.%C%0%at %s
   %e` lets of derived `Ord`) reads back these values. Covered by running
   the derived-equality and derived-order examples in stage 1.
2. *NumCase limit (G8).* `F`, `get` and the `sel`s are compared by their
   arguments when stuck. They are only ever stuck on a variable tag or
   value, where today's `case` was stuck too.
3. *JS extraction.* `get`'s result type is a type family call; if
   `js_repr.rs` picks a representation from a field's static type (a
   `Nat` as a number), a value typed `T.%F t k` must not lose it. The
   `%C%k%sel` cast's base is typed `T.%F c k`, which computes to `A_ck`, so
   extraction should see the concrete type; stage 1 runs one JS example
   with derived `==` on a `Nat` field to confirm.
4. *Run time* of `==` and `<` (above): measured in stage 1.
5. *Universes above `Type`* (above): one family per level.

### 4.4 Kernel options (not recommended)

A `Case` with a default arm, or a primitive "case on constructor tag", is a
kernel change (core.md, a Fable review, the soundness set) and, as §3 says,
doesn't remove the refutation on its own. 4.3 needs nothing new in the
kernel: `NumCase` and rule K are enough.

## 5. Recommendation and plan

Option 4.3. No statement changes: every derived declaration keeps its type,
and computes to the same values on constructors. It is an optimisation of
generated terms; the one trade-off (run-time steps of field reads in derived
`==`/`<`) is measured in stage 1 and is the orchestrator's call by D3447's
rule (results and proofs unchanged; hashes change, which D2303 discounts).

| Stage | What | Model, estimate | Tests |
|---|---|---|---|
| 1 | `T.%F`, `T.%get` (and `PF`/`getP` for proof fields, one family per universe level), `at` as casts; `%C%k` and `%pack` through one-arm `sel`s; `derive_rebuild`'s doc and a pointer in derived-equality.md §5.6; the node guard below; re-record hash snapshots; measure the 100/200/400 × 3 probe (SW-7079's) and a run-time `==` step count on a derived type, before and after; performance-log entry | Opus (generates kernel terms), 60 min agent time (SW-3370's stage 2, the closest past lane, was the same size of change in the same file) | `derive_cost` (all four), examples mentioning `deriving`/`==` on multi-constructor types (derived-equality and derived-order kinds), one JS-extraction example with derived `==`, `hash_stability` |
| 2 (if stage 1's guard shows `<`'s residual Q ≈ 1.9) | find and linearise `<`'s remaining quadratic family | Sonnet, 20 min | the guard |

A Fable or Opus review of stage 1's terms is not needed beyond the usual
Opus code review: nothing in the kernel changes and every generated
declaration is checked by it.

**Guard test** (`crates/driver/tests/library/derive_cost.rs`,
`derived_nodes_grow_linearly_with_constructors`): SW-7079's three-field
`type Node`, at 50 and 100 constructors (100 checks in about 1.5 s after the
change, 2.4 s today), every deriver on. Count the term nodes of the
declarations checked (the count `--timings` reports in its "nodes" column;
the stage 1 lane exposes it to the test if no accessor exists). Assert:

- 100's nodes at most 2.2 times 50's (today about 3.3);
- under 3.5 K nodes per constructor at 100 (today 6.9 K; predicted 2.5 K).

Steps stay guarded by the existing `derived_instances_grow_linearly_with_
constructors` (1 field, 47 and 94); its ratio bound can tighten once stage 1
measures the new figure.

**Prediction, 400 constructors × 3 fields:** about 1.0 M nodes (8.26 M
today), about 54 M kernel steps (139.9 M), about 6.5 s wall (18.5 s),
range 5.5 to 8 s [estimated].

**As built (stage 1, SW-7299).** `T.%F`, `T.%get`, the data fields' `at`s
as casts and `%pack` through a one-arm `%C%packSel`, as above, for each
member, declared on first use (`derive.rs`, `field_family`). Three
differences from the plan:

- `%C%k` stays a full `case` (the fallback in §4.3, "Run time"): as a cast
  through `%C%k%sel` it made a run of derived `==` and `<` 1.84x slower
  and their steps when checking by computing 1.52x [measured].
- Proof fields keep their refuting `at`s (no `%PF`/`%getP`): `%PF`'s arms
  mention every constructor's data `at`s, so it can only be built once all
  of them are, which the rebuild's constructor-by-constructor order doesn't
  give. Fields in a universe above `Type` keep theirs too (no second family).
  Both stay quadratic only in the number of such fields.
- Each `at`'s type is computed with the earlier fields as variables, then
  those replaced by the `at` calls: evaluating a call of an `at` that is a
  cast unfolds it, and the statement would have read `J …` where it read
  `T.%C%0%at s h`.

Measured at 400 × 3 [measured, docs/performance/log.md]: 1.87 M nodes,
85 M steps, 14.9 s against 18.7 s on the same machine. The time missed the
prediction: kernel time per step didn't fall with the node count, and
elaboration didn't shrink.

## 6. Decisions

None for Matt: no derived statement changes, no kernel change, nothing
user-visible but speed. Orchestrator's calls, recorded on the ticket:

- **Option 4.3 over the constant-factor options.** [rec: yes]
- **If stage 1 measures derived `==` field reads at over 1.5x their run-time
  steps today on a `==`-heavy probe, keep `%C%k` a full `case`** (one node
  per arm; still a 5x cut in nodes at 400×3). [rec: decide on the
  measurement]
