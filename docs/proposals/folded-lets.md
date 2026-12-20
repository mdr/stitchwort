# Folded `let`s: a `let`'s variable stays a name in values

SW-7366, 20 Dec 2026, Fable paper lane. No code changed, nothing built.
Probes ran on main's release binary (built 11:38 on 20 Dec, with SW-7364
merged and SW-7365 not), `STITCHWORT_JOBS=2 nice -n 15 … check --no-cache
--timings=all`, one run each, machine in use. Marks: **[measured]** here,
**[read]** from the code, **[argued]**, **[estimated]**.

**Status: stopped early at the orchestrator's request (time).** Sections
1 to 3 and the questions are complete as a first draft. Section 2.4 to 2.6
(unknowns, lifting, the zonk) are argued from a partial reading and need
the audit that stage 0 is; section 4's estimates are rough. What was not
done is listed in section 6.

## Summary

- **The problem.** When the checker meets `let x := v`, it stores `v`'s
  value in `x`'s place, so everything computed afterwards holds `v`, not
  `x`. In memory the copies are shared; written out as a term they are a
  tree. A body whose `let`s each use earlier ones therefore has values
  whose written size doubles with each `let`. Every place that writes a
  value out (case splits, error messages, solving unknowns, lifting a
  `match`, comparing two values) can then take time or space of 2^n. Each
  such place has had its own patch (SW-2512, SW-7364, SW-7365's caps);
  new ones keep turning up, and two more showed up in this note's probes,
  one of them in the kernel.
- **The change.** A `let`'s variable evaluates to a named reference to
  the `let` (here "a folded `let`"), which carries its value and opens it
  only when something has to look inside, as a call of a definition does
  today (a glued call). Written out, it is the variable `x`. Two folded
  references to the same `let` are equal without opening either.
- **What it should do.** Values, terms and messages stay the size of what
  was written: linear in the number of `let`s **[argued]**. The 100-line
  `let`-match chain, 32 s today, should cost what 100 plain `let`s cost,
  tens of milliseconds **[estimated]**. Messages say `t20` instead of
  failing with "too large to write out". The zonk's folding-back
  machinery (`refold`, `around`, `value_forms`), which guesses after the
  fact which values came from a `let`, becomes unnecessary.
- **The kernel.** It already has `let` terms and its typing rule stays as
  it is. Whether the kernel's own evaluation folds too is Q2: the probes
  found a kernel case (comparing two 40-`let` chains never finishes), so
  the recommendation is yes, as a later stage with its own review and a
  `docs/core.md` update.
- **Four questions for Matt** in section 5.

## 1. The problem today, with numbers

### 1.1 What a `let` is in a value **[read]**

`Ctx::define` (`crates/elab/src/check/ctx.rs:527`) evaluates the value
and pushes it into the environment: "what it evaluates to there is
`value`'s value, never a variable of its own" (`docs/proposals/let.md`
§6.1 rule 1). The kernel does the same, lazily (`let.md` §A.3). The rule
was chosen so that no value can mention `x` after `x` has gone out of
scope. Its cost was noted then (`let.md` §4.3, "in the worst case each
`let` doubles the size"), and met with one test under a budget.

Because the name is gone, the elaborated term would compute `v` again at
each use, so the zonk puts names back by search: for each `let` in scope
it reads the value back in up to three forms and looks for them in every
solution (`unify/fold.rs`, `refold`; `lift.rs:2535`, `around`). That is
the subject of `lazy-refold.md` and one of the two capped read-backs
SW-7365 is working on.

### 1.2 Measurements **[measured]**

`let`s bound to `match`es (SW-7351's generators; main now has SW-7364):

| Probe | Result | Elab ms | Steps | Largest read-back |
|---|---|---|---|---|
| chain, 20 lines | ok | 649 | 5,108,235 | 786,432 |
| chain, 40 lines | ok | 4,675 | 39,256,095 | 786,432 |
| chain, 100 lines | ok | 31,611 | 261,554,875 | 786,432 |
| independent, 20 | ok | 99 | 623,427 | 10,001 |
| independent, 40 | ok | 670 | 4,972,147 | 10,001 |
| independent, 100 | ok | 6,596 | 42,451,907 | 10,001 |

Kernel time is 0.1 to 1.2 ms in every row, and the checked terms are
7 to 16 nodes a line. Before SW-7364 both shapes failed from 22 and 24
lines. They now pass, but 100 lines takes 32 s and 7 s: the capped
read-backs run to their caps on each `match` (SW-7365's subject). The
chain grows about 6.8× from 40 to 100 lines, between quadratic and cubic.

`let`s that each use the last twice, `let t{k} := g t{k-1} t{k-1}`
(`gen3.zsh` in this lane's scratch folder), followed by:

| Then | 20 `let`s | 40 `let`s |
|---|---|---|
| a `match` on a `Bool` (`let-chain-match.sw`'s shape) | ok, 72 ms | ok, 162 ms |
| a `match` on `t{N}` itself | ok, 242 ms | ok, 370 ms |
| `let p: t{N} = 0 := byComputing` (false; the message has to show the value) | `E-RESOURCE`, "a value was too large to write out (over 2,000,000 parts)", 366 ms | the same, 265 ms |
| a second chain `u` of the same shape, and `let p: t{N} = u{N} := byComputing` (true) | ok: elab 2.6 ms, **kernel 137.6 ms**, 2,105,632 steps | **no result in 170 s** (stopped by the probe's timeout) |

(The first, second and fourth also report `E-EXPORT` for the probe's
function parameter; that is the probe's fault and comes after checking.)

So, beyond the two shapes already known:

- **An error message fails instead of printing** at 20 `let`s. The user
  gets a resource error with no cause in place of "`t20` is not `0`".
- **The kernel is affected.** Comparing `t20` with `u20` costs the kernel
  2.1 M steps, about 2 per node of the 2^20 tree, and at 40 it does not
  finish. The two values are equal, and each is 40 lines long. This is
  conversion walking two unshared trees; no cap or shared-size count
  helps, because the work is the comparison itself.

Nothing in the repo is near these sizes in one body (SW-7351 §4). The
case for the change is that the class is open-ended: every reader of a
value is a candidate, and each has been found by a user-shaped probe.

## 2. The design

### 2.1 Representation

A new value form beside `Value::Call` (`crates/core/src/value.rs:56`):

    Local(level, Spine, Rc<Unfolding>)

"The `let` variable at `level`, applied to or projected by `spine`,
meaning its unfolding." The unfolding is the `let`'s value (applied to
the spine), computed by `force` the first time something looks inside
and shared by every copy, exactly as for a glued call. The reference
carries its unfolding, so a value still needs no context to be forced.

- **Evaluation.** `Term::Let` evaluates its body with a `Local` in the
  variable's slot instead of the value. `Term::Var` reads the slot as
  now. Applying or projecting a `Local` extends its spine lazily (the
  unfolding is the old unfolding applied), as `project_call` does for a
  call's fields.
- **Running programs** is unchanged: nothing folds while a program runs,
  as for glued calls (`docs/core.md`, "nothing glues while a program
  runs"). The slot holds the value, strict and shared, as today.
- **Small values don't fold.** A `let` whose value is a variable, a
  literal or another `Local` (`let y := x`) gains nothing from a name;
  its slot holds the value as today. This is the rule a glued call that
  "steps at once" follows, and it keeps `let ys := xs; match ys` working
  as it does now. The exact list is stage 0's to settle.

### 2.2 When it opens

| Reader | Behaviour |
|---|---|
| Conversion | Two `Local`s of the same level with equal spines are equal at once. Otherwise the folded side is forced and comparison goes on, as for a glued call against anything else. Conversion may remember pairs of levels already found equal, which makes the `t40 = u40` comparison 40 steps instead of 2^40 (optional, stage 4). |
| Case split, refinement | A `Local` whose value doesn't mention the split variable is kept (`Unchanged`, `substitution_reach` accept it: the reach is the `let`'s own, known once). One that does is rebuilt as a `Local` with the refined unfolding, so later values still share it. No value is written out to do either. |
| A `match` on the `let`, an eliminator, a native needing its number | Forces it, as for a glued call. |
| Read-back for terms (`quote_folded`, zonk, lifting) | Writes `Term::Var` for the level when the `let` is in scope at the place the term goes; otherwise forces and writes the value (2.4). |
| Display | Prints the name. A message can add the value once, on a note line, where it helps ("where `t20 := g t19 t19`"); Q4. |
| Unfolded read-back (`quote_shown`, `byComputing`'s normal forms, decisions on the unfolded goal) | Forces, as for a glued call. These stay as large as the value is; a normal form of 2^40 nodes is not this design's to fix. |

### 2.3 The kernel

Facts **[read]**: the kernel has `Term::Let` (`term.rs:269`) with the
standard rule (`let.md` §A.2), evaluates a `let`'s value only when a term
that mentions it is evaluated, and substitutes it. The evaluator and
`Value` are shared by the elaborator and the kernel, so a new value form
is code in the trusted crate whichever way Q2 goes.

Two possible end states:

- **K1, elaborator only.** `Local` is made only while elaborating (a
  machine flag, as `Globals::glue` is); the kernel's evaluation keeps
  substituting. The kernel accepts exactly today's terms by today's
  process. `docs/core.md` gains one sentence (the form exists and the
  kernel never makes it, as for unknowns). The kernel case in 1.2 stays.
- **K2, the kernel folds too.** The kernel's `Ctx::define` puts a `Local`
  in the slot. The typing rule and the conversion *relation* are
  unchanged (`x` and `v` are still equal; a `Local` is its unfolding);
  what changes is how far checking computes, which is what `docs/core.md`
  already says of glued calls. The spec's "Evaluation and conversion"
  section gets a paragraph for it (D3210), and the change gets a Fable
  review. It removes the kernel case and makes the kernel's refinement
  keep `let`s shared.

Either way the terms the kernel is given are well-typed `let` terms as
now. Recommendation: K2 as the end state, built after the elaborator
stages (Q2).

### 2.4 Scope: where a folded `let` may not be written **[argued; needs stage 0's audit]**

`let.md` rule 2 stays: nothing that outlives the `let` may mention its
variable. Today that holds because values never hold the variable. With
`Local` it holds because every read-back knows which `let`s are in scope
at its destination and forces the others:

- **The type of the whole `let`** is read at the level outside it, so the
  `Local` is out of scope and is forced. Same type as today.
- **An unknown created before the `let` and solved inside it.**
  `unify::rename` works on values and writes a variable only if it is in
  the unknown's spine; meeting a `Local` not in the spine, it forces it
  and goes on. The solution holds `v`, as today.
- **An unknown created inside the `let`.** Its spine can include the
  `let` (as the frozen unknowns of `lift::spine` already do), so its
  solution is a function of `x` and mentions `x` by name. At each use
  inside the scope the argument is the `Local`. This is what lets the
  zonk write `x` without searching for it.
- **Lifted helpers** already re-create the `let`s they use and are passed
  a `let`'s variable (`let.md` §A.4; `lift.rs`, `spine`). Their captures
  become simpler to compute: the values say which `let`s they use.

The risk in this section is a site that reads back at a depth where the
`let` looks in scope but isn't (`let.md` §A.3 listed the term-level sites
for the old rule). That audit is stage 0, and it decides whether the
design goes ahead.

### 2.5 The zonk and elaborated terms

With names in values, a solution is written with `x` wherever the value
came through `x`. `refold`, `around`, `value_forms` and `worth_folding`
(383 lines in `unify/fold.rs`, plus their callers and caps) can go in the
end state; `lazy-refold.md`'s steps become unnecessary.

Elaborated terms change in two directions, both well-typed and equal in
meaning:

- Today a sub-term that merely *happens* to equal a `let`'s value is
  folded to the variable. Afterwards it is not: only what came from the
  `let` is the `let`.
- Today a use is unfolded where the search's caps or `worth_folding` say
  no. Afterwards it stays the variable.

So hashes of some definitions change once (migration cost doesn't count,
D2303), and the end state is more predictable: the term says what the
user wrote. Whether to also keep the coincidence search is Q3.

### 2.6 Definitional behaviour and messages

- **Nothing accepted today should be refused**, and nothing new is
  accepted: `x` is still equal to `v` everywhere **[argued]**.
  Where a reader used to see `v`'s head constructor directly in the slot,
  it now has to force first; every reader of values already forces
  (unknowns and glued calls require it), but readers of the *environment*
  that test a slot's shape (`is_var`, `lets[l].is_some()`, the
  `closure.body.mentions` readers of `semantic-body-readers.md`) need the
  audit.
- **Automation that looks at how a value is written** (`cases`, `rewrite`
  targets, `as_written` search) will see `x` where it saw `v`. Glued
  calls raised the same question and were settled reader by reader;
  the rule proposed here is the same: a search that fails on the folded
  form retries on the forced one.
- **Messages** show the name. Today's show the value, or fail (1.2).
- **The deferred slot** (`Ctx::deferred`: a solved unknown standing for a
  costly value) is subsumed: a `Local` is lazy and computed once, where
  the deferred slot recomputes on every force.

## 3. What it removes, what it costs, alternatives

**Removes** **[argued]**: the exponential read-back in refinement
(SW-7364's subject), in `as_written` search and `around` (SW-7365's), in
the equation generator (SW-2512), in messages and, with K2, in kernel
conversion; the zonk's fold-back search and its caps; the deferred slot.

**Costs:**

- A new value form in the shared evaluator: every `match` on `Value` gets
  an arm (about as many sites as `Value::Call`, which has roughly 100
  mentions in `value.rs`). Most forward to the `Call` handling.
- A scope rule every read-back must obey (2.4): the one new way to be
  wrong, and a silent one if a term mentions a variable out of scope. The
  kernel would refuse such a term (it is ill-scoped or ill-typed), so the
  failure is an internal error, not unsoundness.
- One-time changes to elaborated terms and hashes (2.5).
- Forcing where code used to read a slot directly; a small constant.

**Alternatives:**

| Alternative | Why not chosen |
|---|---|
| Caps and shared-size counts at each reader (SW-7365, SW-2512) | Keeps each known reader from failing, with a defined give-up outcome; leaves the next reader to be found, can't help where the work is real (conversion, messages), and each cap is behaviour to keep stable. Right as the stopgap it is. |
| Sharing-preserving read-back: write the tree as a term with sharing (memo by address, emit `let`s for shared parts) | Fixes size for term output, but invents names the user didn't write, needs every term consumer to respect the sharing, and does nothing for conversion or refinement, which walk values. It rebuilds the `let`s the evaluator just threw away. |
| Hash-consed values, memoised conversion by address | Helps conversion only where both sides are the same pointers (`t` against `u` are not); large change to the evaluator's cost model. |
| Fewer variables in a frozen unknown's spine | Removes the independent shape only; changes helper signatures; a true chain still doubles (SW-7351 §5). |
| Leave as is | The repo is not near the limits. But the failure, when hit, names no cause, and patches so far have cost four lanes. |

## 4. Stages

Each stage merges on its own, with terms and hashes unchanged until
stage 3. Estimates are agent time, rough, from the glued-call stages'
size; none is measured.

| Stage | What | Prediction | Stop line | Model, time |
|---|---|---|---|---|
| 0 | Audit, paper: every reader of a `let` slot and every read-back depth (2.4, 2.6); the list of values that don't fold; how `Local` meets `Unchanged`/`Rebuild`. | A table of sites, each "forces", "keeps" or "needs change"; under 40 sites needing change. | A site where scope can't be decided at read-back time, or over about 80 sites: stop, report to Matt before any build. | Fable, 45 min |
| 1 | `Value::Local` in the evaluator, made by nobody; `force`, conversion, read-back, `Unchanged`/`Rebuild` arms; unit tests in `crates/core`. `docs/core.md` sentence. | No behaviour change: all hashes identical. | Any hash or example change. | Opus, 90 min; Fable review |
| 2 | The elaborator's `Ctx::define` makes `Local`s (flagged off by default until the examples agree); spines of new unknowns include `let`s; fold-back search left on. | 100-line chain under 0.5 s (from 31.6 s); independent 100 under 0.3 s; the `= 0` probe prints a message naming `t20`. Elaborated terms: same or smaller. | Chain at 100 over 3 s, or more than a handful of examples changing meaningfully: stop and report which readers still open the `let`. | Opus, 2 to 3 h, likely two lanes; whole-suite runs by the verifier and Overmind |
| 3 | Remove `refold`, `around`, `value_forms`, the deferred slot and the caps they needed (subject to Q3); re-record hashes. | Elaborated term nodes across std and AoC within ±1% (measured by Overmind before and after); about 600 lines removed. | Term nodes up over 3%, or any run-time regression from a value computed twice: keep the search and report. | Opus, 90 min |
| 4 | K2: the kernel folds; conversion remembers equal pairs of `let`s; spec paragraph (subject to Q2). | `t20 = u20` kernel time from 137.6 ms to under 1 ms; `t40 = u40` checks. Whole-std kernel time within ±2%. | Any accepted-set difference in `examples::soundness` or the fuzzers: revert and report. | Opus, 2 h; Fable review of the kernel change |

SW-7365 should finish as planned: it is the stopgap until stage 2, and
stage 3 removes one of its two sites.

## 5. Questions for Matt

On the decisions page: Q1 is sequencing, so the orchestrator's call (yes:
stage 0 started 20 Dec); Q2 is D4137, Q3 is D4138, Q4 is D4139.

- **Q1: go ahead with stage 0 (the paper audit) and, if it passes its
  stop line, stages 1 and 2?** The problem: values forget `let` names,
  so every reader can blow up, and patches arrive one reader at a time.
  The change: names stay in values. Effect: the 100-line probe from 32 s
  to well under a second **[estimated]**, messages that name the `let`.
  **Rec: yes to stage 0 now; stages 1 and 2 follow if the audit holds.**
- **Q2: should the kernel fold `let`s too (K2), with the spec updated,
  or stay as it is (K1)?** K2 fixes the kernel case measured here (two
  equal 40-`let` chains never finish comparing) and changes how the
  kernel computes, not what it accepts; it is trusted-code change with a
  review. **Rec: K2, as stage 4, after the elaborator stages have run on
  main for a while.**
- **Q3: after stage 2, drop the search that folds coincidental copies of
  a `let`'s value back to its variable?** Dropping it means a term uses
  `x` only where the user's `x` flowed; some programs would compute a
  value twice where today's search happens to share it, and about 600
  lines go. **Rec: drop it, if stage 3's measurement shows term size
  within its stop line.**
- **Q4: in messages, show a folded `let` by name alone, or by name with
  its value on a note line?** User-visible wording. **Rec: name alone in
  the main line; one "where `x := …`" note for each `let` named, value
  cut to a line.**

## 6. Not done

- The audit of read-back sites (2.4) and slot readers (2.6): argued from
  `let.md` §A.3's old table and a partial reading of `lift.rs`,
  `ctx.rs` and `unify/fold.rs`; not checked site by site. It is stage 0.
- `semantic-body-readers.md`, `kernel-unchanged-closures.md` and
  `lazy-refold.md` were read only in summary; their interaction (closures
  capturing a `Local`; `Unchanged` on one) is asserted, not worked
  through.
- How `Local` interacts with gluing switched off, opaque sets (`unfolding`
  lists dropping kept unfoldings) and pattern `let`s was not looked at.
- What other checkers do (`let.md` §3 has sources for the typing rule)
  was not re-checked for the folded representation; no claim about them
  is made here.
- The 200- and 500-line probes were not run (over the three-minute
  limit), and each probe ran once.
- Probes: the session scratch folder, `SW-7366/` (`gen.zsh`, `gen2.zsh`,
  `gen3.zsh`, `run.zsh`, each probe's `out.log`).
