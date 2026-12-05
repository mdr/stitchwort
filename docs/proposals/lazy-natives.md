# Lazy natives: no value computed inside a type unless something takes it apart

**Status:** proposal, 5 December 2026 (SW-6074, Fable paper lane; nothing built or
run). Waiting for D3963 and D3964. Based on the Opus diagnosis,
[SW-6074-diagnosis.md](../reviews/SW-6074-diagnosis.md), and its experiment patch.
Related: [folded-calls.md](folded-calls.md) (glued calls, D483),
[glued-kept-types.md](glued-kept-types.md) (D3680), [native-numbers.md](native-numbers.md),
"Glued calls" in [docs/core.md](../core.md), SW-6017 and SW-6020 (natives kept as
calls), SW-6059 (their depth-limit regression).

Everything here marked *by reading* comes from reading the code at `b66f4ee7f`
and has not been run. Everything marked *measured* is the diagnosis lane's.

## 1. The problem

A statement that only mentions `f x < g y` costs the whole computation of `f x`
and `g y`, even when the proof is a hypothesis of exactly that type.

`m < n` is `Nat.leq (Succ m) n = True`, and `Nat.leq` has a native. A definition
with a case tree is *glued*: applied to its arguments it is a call
(`Value::Call`) that computes only when something looks inside. A native is not:
it runs as soon as it has its arguments, and to run it reads them as numbers,
which forces every glued call in them. So `<`, `≤`, `+`, `-`, `*`, `/` and `==`
on numbers are the one place where a value written in a type is computed
whether or not anything needs it.

Reproducers (measured, main at `bbc3f3795`):

- `a1`: `theorem a1 ∀ (known: Set Nat) (h: unseen (…) < unseen known): unseen (…) <
  unseen known := h`, with `unseen` a count over 10,000 values: 23.6 M steps.
  The same with an ordinary definition in place of `<`: 397.
- AoC 2026 day 5 as it was at `bbc3f3795` (`explore`, `decreasing unseen known`):
  69 s uncached, over 250 M steps on `explore`; and a `match` on an ∃ under a
  goal `unseen … < unseen …` fails with `E-RESOURCE`.

Day 5 has since been rewritten on `Graph.reachable` (`b99e61a7c`), so this is
no longer urgent; it is the general problem of any native over an expensive
definition, and any `decreasing` measure that is one.

### Two corrections to the diagnosis (by reading)

1. **The kernel already checks bodies glued.** `check.rs` `admit_group` turns
   gluing on for every body except a lone `Refl`, and `define_group` (which
   `decreasing.rs` uses for its generated definitions) goes through it. So site
   4 of the diagnosis is not "the kernel evaluates without gluing": it is the
   same eager native, running inside the kernel's glued evaluation. There is
   no separate kernel mode to change, and brief item 2 has no D3680-style
   answer to give: D3680 is already in force there.
2. **Why the experiment left `explore` at 89 M.** The experiment's rule
   (`glues_native`) keeps a native lazy only when one of its arguments *is* a
   glued call. A `decreasing` obligation is `measure x < k`, that is
   `Nat.leq (Succ (unseen known)) k`: the call sits under a `Succ`, the first
   argument is the number `1 + call`, no argument is itself a call, and the
   native runs and reads through the `Succ` (`native::run` → `as_nat_with` /
   `view`, which force every `Succ`'s field). This fits the measurements: the
   probes that fell have a bare call as an argument (`… < unseen known`); the
   one that did not is the generated code, whose right side is the fuel `k`.
   It is a hypothesis until stage 0's probe `a9` confirms it (§7).

## 2. The design

One rule, in the evaluator both the elaborator and the kernel use:

> **With gluing on, a native applied to all its arguments is a glued call
> whenever running it would have to force a glued call.** Otherwise it runs at
> once, as now.

"Would have to force" is decided by reading the arguments the way the native
reads them, in its order, but stopping at a call instead of forcing it (the
reading `native::view_to_call` already does for conversion):

- Every number argument is read without meeting a call (literals, `Succ`s,
  `k + x` over a variable, anything stuck): the native runs now, exactly as
  today. `2 + 3` is `5`, `x + 1` is `Succ x`, `leq 3 x` is stuck as now.
- The reading meets a `Value::Call`, as an argument or under `Succ`s
  (`Succ (f x)`, `k + f x`): the result is `Value::Call(native, args, empty)`.
  Nothing is forced. This covers the `decreasing` shape the experiment missed.
- Forcing that call runs the native as today, forcing what it forces today in
  the same order, and keeps the result as the call's unfolding, as for any
  glued call.

With gluing off (a lone `Refl`'s strict type in the kernel, a running program,
the reference evaluator) nothing changes: natives run at once.

Whether a value is a `Value::Call` is decided when it is built from its term,
not by whether it has been forced, so the rule gives the same value on a fresh
check and a cache replay. The existing pre-forcing of native arguments
(`unforced_number_arg`, which does look at kept unfoldings) then only runs
inside a force, where it affects cost and not the value; the Fable review
checks that no path lets a kept unfolding decide between "call" and "run".

This replaces SW-6017 and SW-6020's mechanism rather than adding to it: today
the native runs and its result is *then* wrapped as its call
(`Frame::GluedNative`); here the call exists first and runs when forced. The
frame, `is_native_call`'s re-forcing and the "closed results aren't kept"
exception all go.

### 2.1 When a native runs

A lazy native call is forced by exactly what forces any glued call: anything
that takes the value apart.

- A `case` or number `case` on it; a native reading it as an argument while
  *that* native is being forced.
- Conversion or unification against something that is not a call of the same
  native with equal arguments: `leq (f 3) 5 = True` proved by `byComputing`
  compares the call with `True`, which forces it and runs the native. So a
  proof by computing over a native comparison still computes; `decide`, `if`,
  `Decidable.elim` and `match` on a comparison all take it apart.
- Unfolded read-back (a term that goes into a checked term, D1293).
- A lone `Refl` in the kernel is checked against the type evaluated strictly
  (unglued), where natives never were lazy, so its speed is unchanged.

What no longer forces: building the value; comparing it with the same call
(arguments first, D483); a reader that only wants a type's head (`number_kind`,
`is_dictionary_type`, `body_in`), since the head of `leq … = True` is the
equation and the call is inside it.

### 2.2 Conversion and the unifier

The kernel's `conv` already compares two calls of one definition by their
arguments first and unfolds both otherwise, and already reads numbers with
`compare_lazily` (SW-1153), which stops at calls. Nothing changes there; lazy
native calls are more calls for it to work on.

The elaborator's unifier still uses `native::compare`, which forces both sides
of `1 + call` even when the two calls are identical. It moves to
`compare_lazily` (the experiment's one-line change). `compare_lazily`'s doc
argues it answers as `compare` does with the same `assign`; the unifier's
`assign` solves metavariables, so the stage checks one thing the kernel's use
never met: that stopping at a call never hides an unknown `assign` would have
solved (a base that is a call against a call goes to `same`, which unifies
them as calls, arguments first, so it should not; by reading).

Other systems, checked against source: Lean 4's kernel
(`src/kernel/type_checker.cpp`, master, read 5 Dec 2026 through a summarising
fetch, so wording is paraphrase) runs its GMP-backed `Nat.add`, `Nat.ble`,
`Nat.beq` and the rest (`reduce_nat`) only from `whnf`, that is when a term's
head is asked for, and from `lazy_delta_reduction`, and there only when neither
side has free variables (or eager reduction is set). On open terms with the
same head it compares arguments first and unfolds on failure
(`lazy_delta_reduction_step`). So Lean's kernel is lazy about natives in the
sense proposed here, because it works on terms; its `reduce_bin_nat_pred` does
`whnf` both arguments once it runs. Not checked: Lean's elaborator
(`Meta.whnf`, `Nat.decEq` instances), Rocq, Agda.

### 2.3 Soundness

The claim: **the set of terms the kernel accepts is unchanged; only how far it
computes changes.**

- A lazy native call is a glued call of the native's definition. core.md's
  "Consequence" already states the invariant for every lazy form: it changes
  when something is computed, never what is equal. This adds no new lazy form,
  only more values in an existing one.
- *Nothing new is equal.* The only new "equal" answers come from the
  arguments-first shortcut on two calls of one native. Equal arguments give
  equal results for a function, and the native computes its definition
  (native-numbers.md, the differential tests). SW-6017 already put native
  calls through this shortcut; the kept call then came with a result, now
  without one, which the shortcut never read.
- *Nothing equal before is now different.* Every "different" answer needs two
  rigid heads (Rule C), and reaching a head forces the call, which runs the
  same native on the same arguments and gives the value the eager run gave.
  So each comparison that ran to a head reaches the same heads.
- *Readers that assume a forced value.* The kernel forces before taking a
  value apart. A native never returns a type, so no type's head becomes a
  call. A number's base can now be a native call where it was a stuck sum or a
  number (`k + call` is already built by `compare_lazily`; value.rs line 39
  says so). The review walks every `match` on `Value::NatAdd`'s base and
  `Value::Nat` for a reader that assumed "a base is never a native call".
- *Kept unfoldings.* As for any call: recorded with their modes
  (`Kept::fits`), recomputed under others.
- *What does change:* resources. A check that ran out of steps computing an
  unused value now passes; one whose forcing nests more deeply could run out of
  frames where it did not (§5, SW-6059). Running out is `E-RESOURCE`, never
  "different" (D2543), so this moves limits, not the relation.

The trusted change is in `value.rs` (`unfold_unless_float`, the removal of
`Frame::GluedNative`, read-back's rule for natives). `conv` and `check.rs` are
not touched. docs/core.md's "Glued calls" paragraph is rewritten in the same
stage.

## 3. Read-back: a function of the value

The experiment wrote a native call as written when it happened to be unforced,
which made a term depend on what earlier work forced. Today's rule
(`matches_at_once` for a native) is history-independent but pays for it by
forcing each argument call, which is forcing site 3 of the diagnosis.

End state: **a native call is read back folded by the rule for every glued
call: as written unless it steps at once.** A native call steps at once when
every call its reading meets steps at once (`def_matches_at_once`, the
existing structural test: the call's case tree matches on an argument that is
already a constructor or number, or on a call that does the same). The test
forces only calls already known to take a step by matching, as it does today
for definitions; it never forces a call to find out what it computes to.

- `xs.length * xs.length`, `r + spread a`, `i < xs.length`: as written, as
  SW-6017 and SW-6020 wanted (their `glue::` tests are the spec).
- `List.length (Cons x xs) + 1`: steps at once, `Succ (Succ (List.length xs))`,
  as now.
- Changed: a native over a call that does not step at once but computes to
  something closed or stuck is now written as the call. Today `double 5 + 1`
  reads back as `11` and `f xs + 1` (with `f xs` stuck) as `Succ (f xs)`; they
  become `double 5 + 1` and `f xs + 1`. That is what an ordinary definition in
  the native's place already gives.

**Hashes change**, for elaborated terms that hold such a read-back (solved
unknowns, generalised goals). The new terms are convertible with the old ones
and are a function of the source alone. `hash_stability` prelude, examples
and projects are re-recorded once, and the std core pins checked. Goal
displays and messages change the same way (D3964).

The as-written read-back (`quote_as_written`) and the unfolded one are
unchanged. `matches_at_once`'s native branch, which forces, is deleted.

## 4. The two elaborator routes that unfold

- **`match` generalisation** (`matching.rs`, by reading; the stage confirms
  which read-back fails). The occurrence test reads the goal with
  `quote_unfolded_keeping`, whose hook unfolds in full every call that
  mentions all the variables the scrutinee is certain to mention, since the
  scrutinee could be hiding in it; only other calls get the capped attempt
  (`quote_at_most`, cap = the scrutinee's size) and are kept as written past
  it. With lazy natives the `Nat.leq` under `<` becomes a call the hook sees at
  all. The folded route: a call that could hide the scrutinee also gets the
  capped attempt first, and past the cap is kept as written and reported
  through the existing "hidden" path (`W-MATCH-UNCONFIRMED`). A scrutinee
  cannot occur inside an unfolding that is cut off for being larger than a
  generous multiple of the scrutinee unless the occurrence is deep in a
  computed value, which is the case the warning exists for. `generalised_scrut`
  also reads the scrutinee's type with `quote_unfolded`; it gets the same
  treatment if the stage finds it on the path.
- **`Exists.elim` motive** (probe `a3`, 3.9 M after the experiment): one
  forcing site in the unifier, not located. With the rule of §2 covering
  calls under `Succ` it may already be gone; if not, the stage finds it with
  the diagnosis's per-phase step counts. Likely candidates by reading: a
  higher-order pattern solution read back unfolded, or `plus_rule` /
  `reread_sum` forcing a sum's second argument.

## 5. What it should do

Measured by the diagnosis's experiment (rule for bare call arguments only):

| Probe | Now | Experiment |
|---|---:|---:|
| `a1` (hypothesis as proof) | 23.6 M steps | 1,609 |
| `a4` (`match` on an ∃) | 39 M | 4,189 |
| `a8` (`Nat.leq 1 (unseen known) = True`) | 17.5 M | 498 |
| `a3` (`Exists.elim`) | 39.6 M | 3.9 M |
| day 5 `unseenShrinks` | 43 M | 4 M |
| day 5 `explore` | 89 M | 89 M |

Estimates for the full design (not measured):

- `a1` stays under 100,000 steps: the regression test, with `a9`
  (`unseen known < k`, the `decreasing` shape).
- Day 5 at `bbc3f3795`: `explore` loses the 73 M steps the kernel spent on
  `unseen` (if §1's second correction holds), leaving on the order of 10 M;
  the `match` form checks. The day's wall time does **not** fall to seconds
  on this alone: `unseenShrinksWith`'s own proof takes 28 M steps and 15-45 s
  of elaboration that the diagnosis could not explain. Expect roughly 60 s →
  20-45 s, and a separate profile of that proof (finding 2).
- Other code: neutral to slightly slower where natives over calls are all
  forced anyway. Each such native now allocates a call and keeps an unfolding.
  D3680 measured glued forcing at about 1.4× unglued on a closed computation;
  the elaborator's `byComputing` over number-heavy definitions (2024 day 22's
  `Nat.iterate 2000 …`) is where it would show. Memory: a native call holds
  its argument calls, but the definitions around them (`next s`) already do,
  so retention grows by a constant factor, not in kind. The verifier and
  Overmind measure the std benchmark and check-closed after the merge; a lane
  runs only `check_work`'s named step tests.
- Depth limit (SW-6059): `Frame::GluedNative` goes, so a recursion through
  `1 + outer k x` no longer carries that frame. Whether the count returns to
  three a level depends on what forcing the lazy call pushes in its place;
  `nat_add_rule::a_read_counts_its_forcing_against_the_depth_limit_on_its_own`
  decides. If it is still four, SW-6059's first option (don't count the frame
  that holds no recursion of its own) applies to the new frame.

Code that relies on eager natives: none can rely on it for *what is equal*
(§2.3). Reliance on *what is written*: tests and proofs that expect a goal to
show `Succ (f xs)` or a computed number where the source wrote a sum over a
call; `rewrite` patterns stated with `Succ (f xs)` against a goal now holding
`f xs + 1`. Not searched for on paper: stage 1 finds them through the goal
snapshots it re-records, and reports each proof that needed a change.

## 6. Calls I made

- The lazy rule looks under `Succ` and `k + x`, not only at bare call
  arguments (§1, correction 2). Without it the `decreasing` shape is missed.
- No change to when the kernel glues. It already glues bodies; the lone-`Refl`
  strict route stays strict.
- One mechanism: lazy calls replace `Frame::GluedNative` rather than sitting
  beside it.
- Read-back's rule for natives is the structural one of §3. Rejected: keeping
  today's forcing rule (it is site 3); the experiment's "as written if
  unforced" (history-dependent); "run at once when the argument calls happen
  to be forced already" (history-dependent values).
- The unifier moves to `compare_lazily`.
- `match` generalisation past the cap keeps the call as written with the
  existing warning, rather than failing with `E-RESOURCE`.
- Not in scope: natives reading more of a number than their definition would
  (`leq (Succ m) 0` is `False` without `m`, but the native reads `m` first).
  With lazy calls it only costs when something forces the comparison; finding
  3.
- Float natives follow the same rule in the same stage only if it falls out of
  the shared code (`unfold_now` routes them separately); otherwise a finding.

## 7. Stages

Estimates are agent time, set from SW-6017 (45 min) and SW-6020 (81 min with
review fixes).

| Stage | What | Model | Est. |
|---|---|---|---:|
| 0 | Probes into the repo as step-budget tests (beside `checking_does_not_compute_unneeded_values` in `crates/bench/tests/check_work.rs`): `a1`, `a8`, `a9` (`unseen known < k` as hypothesis and proof), a `decreasing` definition with a 10,000-count measure, `a4`, `a3`. All but the cheap ones marked as expected to fail. Confirms or refutes §1's correction 2 by `a9`'s count on main and under the experiment patch. | Sonnet | 30 min |
| 1 | The rule of §2 and read-back of §3 in `value.rs`; `Frame::GluedNative` removed; docs/core.md "Glued calls" rewritten; hashes re-recorded. | Opus, Fable review before merge | 90 min + 25 min |
| 2 | Unifier on `compare_lazily`; the `Exists.elim` site (`a3` under 100,000 steps). | Opus | 30 min |
| 3 | `match` generalisation's capped route (`a4` and the day 5 `match` form check). | Opus | 45 min |
| 4 | Measurement after merge: std benchmark, check-closed, day 5 at `bbc3f3795` uncached. Not a lane. | verifier / Overmind | - |

Named tests, one command at a time:

- Stage 1: stage 0's tests; `glue::` in `stitchwort-core` `it` (`-E
  'package(stitchwort-core) & binary(it) & test(/glue::/)'`);
  `nat_add_rule::a_read_counts_its_forcing_against_the_depth_limit_on_its_own`;
  `self_recursion_is_guarded_or_stated`; the natives' differential tests
  (`crates/driver/tests/natives.rs`) by name;
  `soundness_examples_fail_for_the_expected_reason` and the soundness examples
  by name (the standing rule for kernel changes); `task snap:hashes`
  unfiltered, in the background; `check_work`'s step tests in
  `crates/bench/tests`. The verifier adds `tools/fmt --no-cache`, as for
  SW-6017.
- Stage 2: stage 0's `a3`, `a1`; the unifier's number tests the lane names
  from `docs/testing.md`.
- Stage 3: stage 0's `a4`; the `match` generalisation examples by name,
  including the SW-4637 ones `quote_unfolded_keeping` was built for.

Stages 2 and 3 are independent of each other and both need stage 1.

**Stage 1 as built (SW-6111, measured).** The rule looks at every number
argument, not only those the native would reach (§2's reading, simplified:
a call after a stuck argument also makes the native lazy, which only
delays). A native's call that a call unfolds to shares that call's frame
(`Frame::UnfoldedNative`), so `1 + outer k x` takes two frames a level
(SW-6059). Probes with stage 1 alone, then with stage 2's one-line
`compare_lazily` added as an experiment: `a8` 3,296 (passes); `a1` 4.1 M →
4,373; `a9` 4.1 M → 3,405; `a3` 8.4 M → 7,561; `a4` 6.2 M → 7,004 (so stage
3 may not be needed for `a4`); the `decreasing` probe 61 M → 57 M (site 4:
conversion runs two calls of `Nat.leq` whose arguments differ by a shared
`Succ`, and the native reads both numbers in full first, finding 3); the
graph probe is not a native at all (`byComputing` on closed sides compares
them unglued, and the unifier's `forced_rules` forces two values while
checking `Std.Eq.trans`'s arguments).

**Stage 2 as built (SW-6112, folded into SW-6111's branch).** The
unifier's number comparison is `compare_lazily`. It never hides an unknown
that `compare` would have solved: an unknown is a base that isn't a call,
so it reaches `assign` or `same` as it does under `compare`. `compare_lazily`
keeps a call unforced only in two places: handed to `same` against another
base with no `Succ`s left on either side, where the unifier compares it as
any call (an unknown on the other side is solved with the call, which
equals its unfolding; two calls of one definition by their arguments, D483,
and otherwise unfolded); or left inside the other side handed to `assign`,
whose solution then holds the call instead of its unfolding, the same
value. A call whose unfolding holds an unknown under `Succ`s
(`f x` ↦ `Succ ?m` against `3`) is unfolded, since a call against a number,
or against a side with more `Succ`s, is always unfolded first. The one
place a different solution can come out is the call-against-call
shortcut, solving unknowns in the arguments, which the unifier already
used for every other glued call: `Succ (f ?a)` against `Succ (f 3)` now
solves `?a := 3` where `f` ignores its argument, so a later `?a =?= 4`
fails where it used to succeed. Accepted as the orchestrator's call
(SW-6111 review, F3): the same policy as every position that isn't a
number (`Cons (f ?a) xs` against `Cons (f 3) xs`), and the kernel checks
whatever is solved; pinned by
`natives::a_call_under_succ_solves_unknowns_in_its_arguments` (driver,
`elaboration`), where main left `?a` unsolved (`E-UNSOLVED`). The review
also found the read-back's search for whether a call steps at once
recursing through natives on the Rust stack (`f (f (… x + 1) + 1)`); it
is one work list now. Measured:
`a1` 4,373, `a9` 3,405, `a3` 7,561, `a4` 7,004 steps (all un-ignored).

## 8. Questions for Matt

**D3963: build lazy natives as designed here? [rec: yes]**
*Problem:* writing `f x < g y` in a statement makes the checker compute `f x`
and `g y` in full, even when the proof never looks at them; an expensive
measure or bound costs tens of seconds or fails the check (measured: 23.6 M
steps for a one-line theorem). *Change:* number operations over a call wait,
as every other function already does, until something takes the result apart;
this is in the evaluator the kernel trusts, so Opus builds it and Fable
reviews it before merge. *Effect:* that theorem takes about 1,600 steps
(measured on the experiment); what the kernel accepts is unchanged (argued in
§2.3, to be confirmed by the review); number-heavy proofs by computing may
get slightly slower (estimated, to be measured).

**D3964: goals and messages show arithmetic over a call as written? [rec: yes]**
*Problem:* to be the same on a fresh check and a cached one, what the checker
writes back can't depend on what happened to be computed, and deciding by
computing is the cost being removed. *Change:* a sum, product or comparison
whose argument is a call that doesn't simplify on sight is shown as written:
`f xs + 1`, not `Succ (f xs)`; `double 5 + 1`, not `11`. Calls that simplify
on sight (`List.length [x, ..xs] + 1`) still do, and `x + 1` is still
`Succ x`. *Effect:* goals read closer to the source; some hashes and goal
snapshots are re-recorded once; a few proofs whose `rewrite` patterns name the
computed form may need restating (number unknown until stage 1 runs).

## 9. Findings to file

1. The diagnosis's "kernel evaluates bodies without gluing" is not what the
   code does (`admit_group` glues); SW-6074's ticket text should say "eager
   native under a `Succ`" once `a9` confirms.
2. Profile `unseenShrinksWith` at `bbc3f3795`: 28 M steps but 15-45 s of
   elaboration.
3. Natives read more than their definitions: `Nat.leq`, `Nat.sub` and the equality test (`Native::Leq`, `Sub`, `EqNat`)
   read both numbers in full (`as_nat_with`, `view`) before the case tree's
   `leq (Succ m) Zero = False` could answer from the heads.
4. The examples suite has no way to state a step budget
   (glued-kept-types.md, "Not done"); stage 0 puts its probes beside
   `checking_does_not_compute_unneeded_values` in
   `crates/bench/tests/check_work.rs`.
