# A `Quot.lift` wrapped in a record, folded by the checker (SW-6370)

**Status:** design note, 9 December 2026, for one decision of Matt's
(D4026, [§7](#7-decision-for-matt)). A paper lane: nothing in the repo was
built or changed. Probes ran with the main checkout's release binary, copied
to a scratch folder, on a small project of their own. Labels:
**[measured]** (a probe here), **[checked]** (I read the code or doc, at
`55ada0447`), **[cited]** (an outside source or a ticket, linked),
**[inferred]** (my reasoning, not run).

It follows D4025 (Matt, 9 Dec 2026, in chat: "if the checker can handle
that and we don't have to write in a magical performant way that's far
better"), which reverses the std-only route of
[quotient-readback.md](quotient-readback.md) §5. The end state is fixed by
that answer: map operations written plainly,

```
def Map.insert [auto ord: Ord k] (m: Map k v) (key: k) (value: v): Map k v := {
  raw = Quot.lift (rawMap => Quot.mk (Map.Raw.insert key value rawMap)) (a b same => …) m.raw
}
```

read back small, with no helper, no lint, and SW-6342's helpers and `+1`
time constants gone (SW-6371).

## 1. In short

**The problem.** The checker keeps a definition folded when its body *is* a
`Quot.lift` stuck on an unknown quotient (`m.size` reads back as itself),
but not when the lift sits inside a record (`{ raw = Quot.lift … }`), which
is how every operation that returns a map is naturally written. Unfolded,
such a call writes out the lift's function and its respect proof, and they
multiply when nested: `removeNewly … = Some next` read back as 301,681
nodes and `removeNewlyCounted`'s plain proof took 6.7 s
(quotient-readback.md §1, [measured] there). SW-6342 fixed it by hand, with
a helper per operation whose whole body is the lift; that costs ten helper
definitions, declared times moved onto them, one more counted call per
operation (the `+1`s), and a convention anyone can forget.

**The change (recommended: option B).** Teach the kernel's unfolding policy
one more shape of leaf: a constructor of a one-constructor type, at a leaf
of a definition's case tree, with a field that is a `Quot.lift`, counts as a
case on that lift's quotient, exactly as a bare lift leaf does today. Stuck,
the call stays folded; on a `Quot.mk` it computes. It accepts nothing new and
changes no term; it changes what is shown and when things are computed.

**What it should do.** `m.insert k v` reads back as `m.insert k v`, and
`(q.bump 1).bump 2` as itself rather than two lifts [inferred, from the
probe in §3, where Lean's way of writing the same function, which today's
rule already folds, gives exactly that]. `removeNewlyCounted`'s plain proof
about as fast as with the helpers, 0.17 s [estimated from the helper
measurement: the fold happens one level higher, so the read-back is no
larger]. `@[time]` and the call counter see the plain body as they did
before SW-6342, so every `+1` goes away. Users' own quotient records get the
same, without knowing the rule.

## 2. What the checker does today

**[checked]**

- `Def::lift_leaf` is set at admission when the body's case tree has a
  `Quot.lift` leaf (`check.rs:2909`, `value::has_lift_leaf`, which walks
  `Case` and `NumCase` branches only). The machine, reaching such a leaf of
  a call marked to fold (`folds_on_lift`: the flag, and no program running),
  evaluates the lift's quotient (`Frame::LiftQuotient`, `value.rs:2207`);
  a `Quot.mk` computes `f a`, anything else leaves the call folded
  (`stuck_tree`). The reference evaluator mirrors it (`reference.rs:1382`,
  `lift_leaf`).
- A folded lift-leaf call is `is_folded`: conversion, a projection
  (`(f x).raw`, `Frame::CallField`) or a `case` on it unfolds it again
  (`unfold_for`, which walks the tree with folding off), so the policy
  "changes what's shown and when things are computed, never what's equal"
  (map-equality.md §7.2; docs/core.md, "Limits").
- Lift-leaf calls of a **record type** are already handled and tested:
  `proof_equivalence.rs:341` has `liftFn (q) : Fn := Quot.lift (b => { at
  = y => b }) …`, and its properties exercise `liftFn.at`, a field of the
  folded call, in every mode, as does `call_fields.rs:264`
  (`a_lift_leaf_calls_field_stays_the_call_while_gluing`).
- `{ raw = Quot.lift … }` is a constructor at the leaf, so `lift_leaf` is
  false, the call computes to the constructor, and the stuck lift is read
  back in full.
- The declared-time derivation (`time.rs`, `find_lift`) takes the one
  `Quot.lift` of a body, outside binders, wherever it sits, constructors
  included: `@[time "Map.insert"]` worked on the plain form before SW-6342
  (`git show b18114e21^:crates/elab/src/std/Map/Map.sw`, line 2890).
- The call counter (`reference::count_calls`) counts one call per
  definition applied to all its arguments, except lifted helpers (`.%` in
  the name), which are "part of the call that reached it"
  (`reference.rs:224`; `time.rs`, "Helpers"). SW-6342's helpers have
  ordinary names, so each map operation became two counted calls: hence
  `Map.insertTime … + 2` on the helper's time, the `+1` in
  `Map.insertWithQuotTime`, `Map.insertTimeAtMost`, `Set/Time.sw` (four
  constants, plus a `match set with | { items = { raw = q } }`) and
  twelve constants in `Aoc/Year2026/Day03/Proofs/Cost.sw` (`4238daeab`).

## 3. Probes

One project, `Probe.Q`: `Raw = { a, b }` related by equal sums, `Q = {
raw: Quot Raw Raw.Same }`, and `bump n` written three ways. **[measured]**

| Form | Body | `(q.bump 1).bump 2 = q` by `byComputing`: "computing the left side gives" |
|---|---|---|
| plain (D4025's) | `{ raw = Quot.lift (x => Quot.mk (Raw.bump n x)) (x y same => Quot.sound …) q.raw }` | `{ raw = Quot.lift (x => Quot.mk { x \| a = x.a + 2 }) (x y same => Quot.sound (Raw.bumpRespects 2 x y same)) (Quot.lift (x => Quot.mk { x \| a = x.a + 1 }) (…) q.raw) }` |
| helper (SW-6342's) | `{ raw = Q.bumpQuot n q.raw }`, the helper's body the lift | `{ raw = Q.bumpQuot 2 (Q.bumpQuot 1 q.raw) }` |
| Lean's (`ExtDHashMap.insert`) | `Quot.lift (x => ({ raw = Quot.mk (Raw.bump n x) }: Q)) (x y same => Eq.cong (r => { raw = r }) (Quot.sound …)) q.raw` | no such note: the left side stays `(q.bumpL 1).bumpL 2` |

Also measured: on a `Quot.mk`, the plain and Lean forms both compute
(`({ raw = Quot.mk r }: Q).bump 1 = { raw = Quot.mk (Raw.bump 1 r) }` by
`byComputing`); and `q.bump 1 = q.bumpL 1` is **not** `byComputing` for an
open `q`: the two forms are different terms (no rule commutes a record past
a lift), so the Lean form is not a free respelling.

The Lean row is what option B would show for the plain form: under B, the
plain form's leaf counts as a case on `q.raw` exactly as the Lean form's
lift does today, and nesting folds for the same reason (the outer call's
quotient, `(q.bump 1).raw`, is a field of a folded call, which unfolds to a
stuck lift, so the outer call stays folded too). **[inferred]**

## 4. Options

### A. Elaborator hoist: move a non-leaf lift into a generated definition

After a definition's body is elaborated, every `Quot.lift` (all six
arguments, data, not erased) that isn't a case-tree leaf is replaced by a
call of a generated `f.%lift1`, whose parameters are the lift's free
variables and whose body is the lift, as `match`es become `f.%match1`
([body-match-lifting.md](body-match-lifting.md); `lift.rs`).

- **What users see.** `m.insert k v` computes to `{ raw = Map.insert.%lift1
  m key value }` (or `(helper 1 of Map.insert)`, as nested-data helpers are
  shown): the SW-6342 shape, with a name nobody wrote, one level below the
  call they did write. Computed goals and `byComputing` notes show it.
  `axioms` still finds `Quot.sound` (it scans every definition it reaches,
  docs/core.md, "Quotients"). `uses` already treats `.%` names as helpers
  (`uses.rs:69`). Hashes of every definition with a wrapped lift change, and
  each gets a new helper (migration; D2303).
- **`@[time]`.** The helper is a `.%` name, so the counter doesn't count it
  and the `+1`s go [checked: the counter's rule]. But `Map.insert`'s kernel
  body no longer has a lift, and the helper's body is one, so `find_lift`
  and `Walk::cost` must look through a call of a `%lift` helper to its body
  (substituted with the call's arguments): about 40 lines in `time.rs`,
  and the derived statement changes shape (the representative is bound for
  the helper's quotient argument). [inferred]
- **Trusted code.** None: the kernel checks the helper and the call as it
  checks any definition.
- **Users' own quotients.** Every shape: a lift in a record, a pair, a
  `Some`, an argument, a `let`. Broader than B.
- **Cost.** A new elaborator pass (find the lifts, captures, naming in
  source order beside `%match`, the exclusion of a lift that mentions the
  owner or anything pending, the check cache's view of generated
  definitions), the time look-through, a printer rule if `%lift1` should
  read better, examples. About 150 to 250 lines, Opus, 1.5 to 2 h of agent
  time [estimated]. Risk medium: it changes the term of every definition
  with a wrapped lift, in std and in users' code, and a new generated-name
  family must stay in step with every reader of `.%` names (counter, time,
  `uses`, the lint trial's helper comparison, the editor).

### B. Kernel: a lift wrapped in a one-constructor constructor is a lift leaf (recommended)

`has_lift_leaf` also accepts, at a leaf of the case tree, a constructor of a
data type with one constructor and no indices, one of whose fields (not a
proof) is a full `Quot.lift`. The machine and the reference evaluator treat
that leaf as they treat a bare lift leaf: for a call marked to fold, evaluate
each such field's quotient; if every one is a `Quot.mk`, evaluate the leaf as
usual; otherwise the call stays folded. Folding off (a program running, or
`unfold_for`'s walk) is unchanged: the constructor is built with the stuck
lift in it, as today.

- **What users see.** Goals, hypotheses and `byComputing` notes show the
  call as written: `m.insert k v`, `a ∪ b`, `(q.bump 1).bump 2`. No new
  names, nothing in `uses` or `axioms` changes, and no term or hash changes
  because of the rule (only the admitted flag `lift_leaf`, which isn't
  hashed). SW-6371's return to the plain form changes std's hashes
  (migration).
- **`@[time]`.** Nothing to do: the plain body is what `find_lift` and the
  counter read before SW-6342 [checked, §2]. The time theorems go back to
  their pre-SW-6342 statements and proofs (`Map.insertTimeBound` on
  `Map.insert`, `Map.insertTime … + 5`), and every `+1` and the
  `match … with | { raw = q }` workarounds go. One thing to watch: proofs of
  the old statements that used `m.insert …` computing to a record now meet
  a folded call; conversion unfolds it, so [inferred] they hold.
- **Trusted code.** About 40 to 60 lines in `crates/core`: `has_lift_leaf`
  (one more pattern), the machine's tree walk (a frame like
  `LiftQuotient` holding the constructor, which evaluates the fields'
  quotients and either continues into the constructor or calls
  `stuck_tree`), and the reference evaluator's `eval_tree`. Everything
  downstream of a folded call (projections, record eta, a `case` on it,
  conversion unfolding it, rule C's limits) is the path existing lift-leaf
  calls of record type already take (§2, `liftFn`), so nothing new there.
  docs/core.md: the "Limits" bullet, "Opens by tree" and "The lift rule"
  paragraph name the wrapped leaf.
- **Why it's safe [inferred].** Folding only delays unfolding: every place
  that needs the body (`is_folded`) already unfolds lift-leaf calls, and the
  flag is computed by the kernel from the checked body, never taken from
  the elaborator. Termination: folding more can only stop a computation
  earlier (docs/core.md, "Unfolding policy"'s size argument is unaffected).
  The danger is completeness, a comparison answering "different" for a
  folded call it should have opened; the test of record
  (`proof_equivalence.rs`, property 2, "Wrapping") gets a wrapped lift leaf
  as one more lazy form, so it is checked in every mode.
- **Users' own quotients.** Any record (or one-constructor type) around a
  lift: the common way to make a quotient-backed type. Not covered: a lift
  under a constructor with several constructors (`Some (Quot.lift …)`), or
  in an argument or a `let`. Those read back as today; none exists in std
  [checked: every `Quot.lift` in `std/Map/Map.sw` is a bare leaf or a
  record's field before SW-6342].
- **Cost.** Opus, about 1 h of agent time, plus a kernel review (Fable, per
  CLAUDE.md, "Choosing the model") [estimated].

### C. Lean's way: abstract proofs, and write the record inside the lift

- **How Lean's library writes it [cited].** `Std.ExtDHashMap` is a
  structure around a `Quotient`, and `insert` is `m.lift (fun m => mk
  (m.insert a b)) (fun m m' h => sound (h.insert a b))`: the structure is
  built *inside* the lifted function, so the body is the lift
  ([ExtDHashMap/Basic.lean](https://github.com/leanprover/lean4/blob/master/src/Std/Data/ExtDHashMap/Basic.lean)).
  Lean's `whnf` has no rule that keeps a definition folded because of a
  stuck lift: `reduceQuotRec` reduces `Quot.lift` (major premise at
  argument 5) only on a `Quot.mk`, and folding is otherwise smart
  unfolding and matchers
  ([Meta/WHNF.lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Meta/WHNF.lean)).
  In Stitchwort that form already folds (§3); it's the SW-6342 convention
  with no helper, but it is a convention all the same, it needs a
  congruence step in every respect proof (`Eq.cong (r => { raw = r })`),
  and it isn't D4025's plain form: the two aren't convertible (§3), so
  `(m.insert k v).raw` would stop computing to a lift and proofs that read
  it would change.
- **`abstractNestedProofs` [cited].** Lean replaces "proofs nested in `e`
  with new lemmas", skipping atomic and trivial ones (`fun x => f x a`) and
  descending through lambdas, `let`s, applications and projections
  ([AbstractNestedProofs.lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Meta/AbstractNestedProofs.lean)),
  on every non-recursive definition (quotient-readback.md §9). Applied
  here, the respect proof would become a theorem `Map.insert.proof_1 key
  value`, and since theorems never unfold (rule F), `Quot.sound`'s two
  ends would vanish from read-back: most of a union's 3,015 nodes, 8 of an
  inserted value's 13 copies (quotient-readback.md §2). But the lift's
  function stays open and nothing is folded, so goals still show the lift.
  It is the elaborator form of quotient-readback.md's option (a), and its
  better target is `Rat`'s proof fields (§6 there), not this.

### D. Compared

| | Goals show | `@[time]`, `+1`s | Trusted code | Users' quotients | Terms, hashes | Cost |
|---|---|---|---|---|---|---|
| A. hoist | `{ raw = Map.insert.%lift1 … }` | look-through in `time.rs`; `+1`s go | none | every shape | every wrapped-lift definition, plus helpers | 150-250 lines, medium risk |
| **B. kernel leaf** | **`m.insert k v`** | **unchanged from before SW-6342; `+1`s go** | **40-60 lines, reviewed** | **records (the common shape)** | **none from the rule** | **about 1 h + review, low risk** |
| C. Lean's form | `m.insert k v` | as B | none | only if written so | std's | a convention, which D4025 declines |
| C'. abstract proofs | the lift, smaller | unchanged | none | every definition | every definition with a proof inside | large, a separate question |
| SW-6342 today | `{ raw = Map.insertQuot … }` | declared on helpers; `+1`s | none | only if written so | — | a convention |

## 5. Recommendation

**B.** It is the only option that gives D4025's end state as stated: the
plain form, read back as the call the user wrote, with nothing generated
and nothing to remember. It is a small, local extension of a rule the
kernel already has, whose downstream paths (a folded lift-leaf call of
record type, its fields, its unfolding for comparison) already exist and
are tested; the new code is where a leaf is recognised and where its
quotient is looked at. It is a kernel change, so it is Matt's (D4026), and
it gets a kernel review.

A is the right tool if a later need covers lifts in arbitrary positions;
nothing measured needs that, and it reintroduces generated names in exactly
the places (goals, notes) that D4025 wants clean. C is how Lean does it, but
a convention in source is what D4025 turned down. C' stays with
quotient-readback.md's (a), gated on its pilot.

**Calls I made (implementation details, the orchestrator's unless Matt
objects):**

- The leaf is a constructor of a type with one constructor and no indices;
  fields that are proofs don't count; folding when *any* such field's lift
  is stuck (the analogue of "every case it reaches can step").
- One level only: a constructor whose field is a lift. A constructor whose
  field is a *call* of a lift-leaf definition (`Set.insert`'s `{ items =
  Map.insert … }`) is not a leaf; under B, `s.insert k` reads back as `{
  items = s.items.insert k () }`, a few nodes. Making that fold too
  ("transitive" leaves) would be a further kernel change; I'd bring it back
  as a D question only if stage 3 shows `Set` goals that need it.
- No lint, no helper, as D4025 says.

## 6. Stages

Estimates are agent time, from similar past lanes (SW-6342 took about
50 min for the opposite rewrite).

| Stage | What | Model | Estimate |
|---|---|---|---|
| 1 | Kernel: wrapped lift leaf in `has_lift_leaf`, the machine (`value.rs`), the reference (`reference.rs`); docs/core.md ("Opens by tree", "Limits", the lift rule); `proof_equivalence.rs` property 2 with a wrapped lift leaf, a `call_fields.rs` case for a field of a folded wrapped call; `examples/accept/` with §3's plain `Q.bump` (folded goal, `Quot.mk` computing, the A8 analogue `rfl: observe q = { raw = Quot.lift f h q }`); the run-time fold-off checked under `test` and `run`. Soundness set run in full (memory: "Soundness set for kernel changes") | Opus | 60 min |
| 1r | Kernel review of stage 1 | Fable | 30 min |
| 2 | SW-6371: Map's ten operations back to one block; the `…Quot` helpers removed; time theorems restored from `b18114e21^` (`Map.insertTimeBound`, `Map.insertWithTimeBound`, the `AtMost` forms); `Set/Time.sw` and AoC day 3's `Cost.sw` constants back (−1 each, the `match` workarounds gone); docs/syntax.md "Declared times" paragraph; std hash snapshots; `check --std` of Map, Set, Bag, Bimap, `Set/Time.sw`, `Bag/Time.sw`, and the day 3 check | Sonnet | 45 min |
| 3 | Measure (below), and the performance-log entry | the stage 2 lane | in stage 2 |

## 7. Decision for Matt

- **D4026: let the checker keep `m.insert k v` folded by itself, by
  extending its rule for quotients to a lift wrapped in a record? [rec:
  yes.]** *The problem:* a map operation written the plain way (`{ raw =
  Quot.lift … }`) is read back as its whole lift, proofs included, and
  nested operations blow up (6.7 s for one proof); today's fix is a hand
  written helper per operation, which costs an extra counted call (the
  `+1`s in std's and AoC day 3's time bounds) and a rule people must know.
  *The change:* about 50 lines in the kernel's evaluator (trusted code,
  reviewed) so that a definition whose result is a record around a stuck
  lift stays folded, as one whose result is the bare lift already does;
  then std goes back to the plain form. The alternative is an elaborator
  pass that writes the helpers automatically, with generated names in
  goals. *What it should do:* goals show `m.insert k v` instead of a lift
  or a helper; `removeNewlyCounted`'s plain proof about 0.17 s (estimated,
  as measured with the helpers); the `+1` constants and the helpers go;
  users' own quotient records get it free. It accepts nothing new.

## 8. How to tell it worked

- **Stage 1 [to measure]:** §3's probe: `(q.bump 1).bump 2 = q` fails with
  no "computing the left side gives" note (the side stays the call), as the
  Lean form does today; `STITCHWORT_BIG_READBACK` shows `m.insert k (a ∪
  b)` (over generic keys, as in quotient-readback.md §2) under 30 nodes
  against 39,494 for the plain form today.
- **Stage 2 [to measure]:** with std back in one-block form,
  `Aoc.Common.Proofs.removeNewlyCounted` written as the plain proof from
  before SW-6311: about 2.8M steps and 0.17 s, largest read-back under 700
  nodes (the helper figures, quotient-readback.md §1); `removeNewlyShape`
  about 0.012 s. No `def Map.…Quot` helper is left in `std/Map/Map.sw`
  (`Map.liftBinaryRaw`, a lift leaf from before SW-6342, may stay), and its
  operations and time theorems read as at `b18114e21^`. The cost audit
  (verifier) passes with the old constants.

## 9. What this note did not do

- Nothing was built; B's fold and its read-back sizes are inferred from the
  Lean-form probe, which exercises today's rule on the same shape one level
  inside.
- It didn't time anything: the 0.17 s target is the helper measurement of
  quotient-readback.md.
- Outside sources were read on 9 Dec 2026 at `master`; no versions pinned.
