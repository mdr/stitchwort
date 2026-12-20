# Folded `let`s: a `let`'s variable stays a name in values

SW-7366, 20 Dec 2026, Fable paper lane. No code changed, nothing built.
Probes ran on main's release binary (built 11:38 on 20 Dec, with SW-7364
merged and SW-7365 not), `STITCHWORT_JOBS=2 nice -n 15 … check --no-cache
--timings=all`, one run each, machine in use. Marks: **[measured]** here,
**[read]** from the code, **[argued]**, **[estimated]**.

**Status: first draft (SW-7366, stopped early), then stage 0's audit
(SW-7427, 20 Dec 2026).** Sections 2.4 to 2.6 are the audit's; 4.1 is its
verdict: the design as drafted fails stage 0's stop line, and passes with
four amendments to 2.1 and 2.2 (table in 2.4.1), which those sections'
text does not yet show. Section 4's table is the draft's; 4.1 revises
it. Section 5 has one new question. What was not done is in section 6.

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

### 2.4 Scope: where a folded `let` may be written (stage 0's audit, SW-7427)

Audited 20 Dec 2026 against main at `53505b9542`, by reading; the probes
are in 2.4.4. The elaborator has about 650 read-back calls and about 190
matches on `Value::Call`, so the tables go by the entry point a site
reads through, not call by call; 2.6 says which sites were not read.

#### 2.4.1 What the audit changes in 2.1 and 2.2

Four statements of the draft don't hold. Each has a fix that keeps the
end state; the tables below assume the fixes.

| # | The draft said | What the code shows **[read]** | Amendment |
|---|---|---|---|
| A1 | "Every read-back knows which `let`s are in scope at its destination" (2.4); two `Local`s "of the same level" are equal (2.2) | A read-back gets `(g, level)` and nothing else, and `cx.g()` is the elaborator's one `Ev`, not the context's. A level is reused once a `let` ends: in `let r := (let y := g x; mk y); z => r`, `r`'s type holds `y`'s reference and `z` takes `y`'s level, so "level below the depth" would write `Box z`. Values outlive their scope in at least 20 stores (2.4.3). | A `Local` carries an identity, minted by `Ctx::define` and again by each refinement of the `let`. Equality is by identity, never by level. A read-back writes the variable only where its caller passes a scope (level → identity, from `cx.lets`) that has this identity at this level; with no scope, or a different identity, it opens. So the default at every existing site is today's term. |
| A2 | `Term::Let` evaluates its body with a `Local` in the slot (2.1) | `eval` runs inside closures, solutions and unfolded definitions, where an environment position is not a context level and read-back has emitted no `let` to refer to. | Only `Ctx::define` makes a `Local` (and the kernel's, under Q2). `eval`'s `Let` arm keeps substituting. |
| A3 | The unfolding is an `Rc<Unfolding>`, "exactly as for a glued call"; the deferred slot is subsumed (2.1, 2.6) | A call's kept unfolding is valid for one set of modes (gluing, erasure, a program running, the kernel, the opaque definitions visible: `value.rs`, `Modes`) and is recomputed from the call when they differ. A `Local` has nothing to recompute from. | A `Local` wraps exactly what the slot holds today: the value computed at `define` when cheap, else the deferred placeholder. Opening it gives today's value in every mode, so gluing off and `unfolding` lists need no rule of their own. Applying or projecting a `Local` opens it (no spine in stages 1 to 3); a function `let` has no folded form today either (`value_forms`). The deferred slot stays. |
| A4 | An unknown's spine "can include the `let` (as the frozen unknowns of `lift::spine` already do)" (2.4) | Frozen unknowns are never solved by unification (`lift.rs`, `spine`'s doc). `solve` needs every spine argument to force to a distinct bare variable; a `let`'s argument forces to its value, so the unknown would stay unsolved, and after the `let` ends the argument is no longer even a reference (`p3` in 2.4.4, accepted today). | A `let`'s position in a spine is never inverted. Where the argument is still that `let`'s `Local`, occurrences of the same identity in the other side become the parameter; otherwise the position is ignored, as a one-value argument is today (`solve`, the `has_one_value` arm). Ignoring is always as general, because the position only ever receives the `let`'s value: today's unknowns don't have the position at all. |

Two more rules follow from A1 and are what keep "nothing accepted today
is refused" true by construction rather than site by site:

- **Every existing forcing function opens a `Local`**: `force`,
  `force_ref` and also `force_solved` (which stops at a call: with
  `let n := List.length xs`, its readers see the call, as today). The
  readers that keep the name use a new entry that stops at a `Local`.
- **`is_var` is unchanged**: a `Local` is not its slot's own variable, and
  `lets[l]` still says the slot is a `let`. All 18 readers (`matching`,
  `lift`, `cases`, `facts`, `decide_match`, `induct_match`) read the slot
  unforced, so they answer as today.

#### 2.4.2 Sites, by what they must do with a `Local`

"Keeps" means writes or compares the name; "opens" means today's
behaviour; "safe" is whether the choice can change what is accepted or
what a term means.

| Site (`file`: function) | Today, for a `let`-bound value | With `Local` | Safe? |
|---|---|---|---|
| `core/value.rs`: `force`, `force_now`, `force_ref`, `force_solved`, `needs_forcing` | sees the value | opens | yes: identical |
| `core/value.rs`: `quote_as_until`, mode `Unfolded` (`quote`, `quote_at_most`, `quote_shown*`, `quote_unfolded_*`; the kernel's read-backs; `byComputing`, decisions) | writes the value | opens | yes; as large as today |
| same, modes `Folded`, `AsWritten` (`quote_folded`, `quote_as_written`) | writes the value | keeps where the caller's scope has it, else opens (A1) | yes, given A1; each caller that passes a scope is listed below |
| `core/value.rs`: `conv_step`, `same_layer`, `shape_hash` and `identical` (conversion's memo); `core/unify_index.rs`; `elab/unify/structure.rs`, `calls.rs` entry | walks, hashes or indexes the value | same identity: equal at once, and hashed by identity; else opens | yes: a `Local` is its value |
| `core/value.rs`: apply and project (`apply_step`, `project_call`), natives, `case_tree` | computes on the value | opens (A3) | yes |
| `core/check.rs`: `refine_in`, `identity_in`, `Rebuild`, `Unchanged::look`, `substitution_reach`; `core/value/closure_env.rs` | walks or re-reads the value in every later slot | **needs change**: refine a `let`'s slot once (new identity, A1), put it in the substitution's environment, and have later slots refer to it. `identity_in` gives a non-variable slot `Value::var(l)`, which nothing reads today and everything would. A `Local`'s reach is its value's. | yes if identity is checked: an escaped `Local` of another `let` at the same level must be opened, not replaced |
| `elab/check/ctx.rs`: `Ctx::define`, `deferred`; `g()`, `reset`, `save`, `from_draft`, `from_parts` | slot holds the value | makes the `Local` except for a value `bind::cheap` accepts (variables, literals, constructors, at most 64 nodes) or a function; carries the scope | n/a |
| `elab/unify/solve.rs`: `solve`, `solve_abstracting`, `prune`, `prune_variable` | a `let` is never in a spine | A4 | **the one rule whose soundness is argued, not inherited**: it needs a Fable review with stage 2b |
| `elab/unify/solve.rs`: `rename_in`, `strengthen` | writes the value | keeps where the identity is a spine position of this unknown, else opens; as `rename_call` does for a call | yes: decided from the renaming, no context needed |
| `elab/check/messages.rs`: `fresh_meta`, `fresh_meta_of`; `matching.rs`: `unknown_type` | leave `let`s out of spines | include them (stage 2b) | with A4 |
| `elab/unify/zonk.rs`: `zonk_solved`, `zonk_call`, `zonk_let` | evaluates the solution over plain variables, reads back, then `refold` searches | no change needed: over plain variables a solution that takes `x` reads back as `x`. `refold` stays until stage 3. | yes |
| `elab/effects.rs`: `pure_let`; `chain.rs`: `around`; the other 11 callers of `define` (`cases.rs` ×7, `records.rs`, `patlet.rs`, `goals.rs`, `lib.rs`) | the block's type "never mentions the name" (`pure_let`'s comment) | in inferring mode the type returned holds the `Local` past `reset`. Nothing to do under A1 (it opens when read outside); without A1 this is the escape of 2.4.4's `p1`, `p5`. | yes under A1 |
| Messages: `Ctx::show*`, `quote_for_note`, `first_difference*`, `pretty` | prints the value, or fails (1.2) | keeps (Q4); a `let` with no name the user can write (`define(None, …)`, `%`-names, pattern `let`s' hidden slots) prints its value | display only |
| Annotations and terms kept at the same context (`cx.quote_folded` for a `let`'s `ty_term`, checked arguments) | writes the value; `share_lets` folds one case back (`interfaces.rs:3078`) | keeps | yes: the term stays under the `let` |
| **`elab/lift.rs`: `draft_with` (`draft.goal`), capture types, `admitted_call`, `unrefine` for a type; `local.rs` helper types; lifted proofs' statements** | writes the value: "a type quoted from a value never mentions one" (`unrefine`'s doc) | **must open**, or re-create the `let` in the helper's type. Kept as a name, the helper's parameter `x` would no longer be known to be `v`, and helpers that check today would not. | opening is safe; the size of such a type stays as today (2.5) |
| `elab/lift.rs`: `unrefine_before` for a body, `around`, `lets_used`, `captures` | re-creates the `let`s, finds uses by search | keeps (the draft's scope is `draft.lets`); the search goes in stage 3 | yes |
| **Occurrence searches**: `matching.rs` generalising a scrutinee, `matching/as_written.rs`, `rewrite.rs` and `rewrite/as_written.rs`, `cases.rs` facts, `unify/fold.rs` `value_forms` | compare read-backs of the value | **open in stage 2** (identical results, today's cost and caps). The draft's "retry on the forced form" is not enough: with some occurrences behind `x` and some written out, a folded search abstracts only part, and the branch goal keeps an unrefined `x`. Each needs its own rule (2.5). | opening is safe; keeping is not, yet |
| `elab/matching/untouched.rs`: `closure` (reader 5 of `semantic-body-readers.md`) | reads which variables a re-read type mentions | once refinement keeps names, a body mentions `x` where it mentioned `v`'s variables: it must follow `x` to its value's reach | wrong answer would skip a refinement; change with stage 2b |
| The other seven `closure.body.mentions(0)` readers (`cases.rs`, `literal_facts.rs`, `walk`, `apply.rs`, `cost.rs`, `lint.rs`) | read the body as written | no change: a `Local` lives in the closure's environment, and index 0 is the closure's own parameter | yes |
| Raw matches on `Value::Call` with no `force_solved` in the file: 28 in 12 files (`ring.rs` 7, `check/messages.rs` 6, `omega/library.rs` 4, `matching/untouched.rs` 2, eight more) | see the call | **not read here.** Each either forces first (no change) or must open the `Local` before looking | stage 2a reads them; a miss shows as a tactic not recognising a call behind a `let` |
| `elab/kernel.rs` `without_glue` (4 callers); erasure; programs (`byComputing`, tests) | slot value as computed at `define` | opens (A3): the same value | yes |
| Kernel (`core/check.rs` `Ctx::define`, `eval`) under K1 | its own pending `let`s | never makes or meets a `Local`, except in a type the elaborator passes in, which conversion opens | yes |
| Codec, check cache, hashes | terms only | none: no value is stored | yes |

Sites needing a change: about 25 (10 in `crates/core`, 15 in the
elaborator), plus up to 28 unread raw matches.

#### 2.4.3 Values that outlive their `let`

Stores that keep a value past `Ctx::reset` **[read]**: unknowns' types
and subjects (`state/metas.rs`: `Meta::ty`, read by `solve.rs`,
`structure.rs`, `closing.rs`, `search.rs`, `rewrite.rs` in other
contexts), `instance`, `fallback`, number literals; `state/decl.rs`
(`body_type`, `written_expected`, `hole_log`); `nav.rs` hover notes
(saved with the names, not the `let`s); goal steps and snapshots
(`goals.rs`); drafts, saved contexts and queued checks (these carry their
own `lets`, so they are self-consistent); the context's own `types` (a
later variable's type naming an ended `let`). None can be found by a rule
at the `let`'s exit, which is why A1 puts the test in the read-back.

#### 2.4.4 Probes **[measured]**

Main's binary, `STITCHWORT_JOBS=2`, one run (`esc.sw`, `bad.sw` in this
lane's scratch folder). All of these are accepted today and must stay so:

| Probe | Shape | Today |
|---|---|---|
| `p1` | `let r := (let y := g x; mk y); r`, the inner block's type `Box y` used outside | ok |
| `p2` | an unknown made before `let y`, solved under it by `mk y` | ok |
| `p3` | an unknown made under `let y` (`[]`'s element type), solved after it | ok |
| `p5` | `p1`, then `z => r`: `z` takes `y`'s level | ok |
| `p6` | a function `let` using an earlier `let`, called in both arms of a `match` | ok |
| `bad` | `p5` with a wrong type | "expected `Box x`, but this has type `Box (g (g x))`": the value, correctly, since `y` is out of scope there |

### 2.5 The zonk and elaborated terms

With a `let` as a position of an unknown's spine (A4), a solution is
written with `x` wherever the value came through `x`, and `zonk_solved`
needs no search for those. `refold`'s callers are three, not one: the
zonk, `lift.rs`'s `around`, and `Ctx::share_lets` (dictionaries,
`interfaces.rs`). The zonk's can go once stage 2b is in; `around` only
once lifting keeps names in bodies; `value_forms` only when no
occurrence search uses it. `lazy-refold.md`'s steps are unaffected until
then (its forms are computed over plain variables, where there is no
`Local`).

Elaborated terms change in two directions, both well-typed and equal in
meaning:

- Today a sub-term that merely *happens* to equal a `let`'s value is
  folded to the variable. Afterwards it is not: only what came from the
  `let` is the `let`. (This also retires `type_fixed`'s worry: what
  flowed from `x` has `x`'s type.)
- Today a use is unfolded where the search's caps or `worth_folding` say
  no. Afterwards it stays the variable.

What the audit takes away from the draft's claim that the class is
closed by construction: three kinds of reader keep opening the `let`
until each is changed on its own, and they include the ones SW-7351's
chains are slow in **[read; which dominates is not measured]**:

- helper signatures (a lifted `match`'s goal and capture types), unless
  the helper's type re-creates the `let`;
- occurrence searches (a `match` generalising its scrutinee, `rewrite`,
  `cases`), which need a rule for "`x` is an occurrence of `v`";
- unfolded read-backs, by design.

### 2.6 Definitional behaviour, and what was not read

- **Nothing accepted today is refused, and nothing new accepted**, holds
  for every reader that goes through `force`, `force_solved` or a
  read-back without a scope: they see today's value **[argued from the
  two rules in 2.4.1]**. It is at risk only at the sites that opt in, and
  of those only A4 (solving), refinement and `untouched.rs` can change
  what is accepted; the kernel re-checks every term, so a mistake there
  is a refused program or an internal error, not unsoundness.
- **Closures.** A closure made under the `let` captures the `Local`.
  Applied later, in or out of scope, its result holds the reference, and
  A1 decides at read-back. `kernel-unchanged-closures.md`'s walk of a
  closure's environment (kernel only) gives a `Local` its value's
  answer.
- **`let` in a type** (`chain::check_type`) and a `let` inside a term
  evaluated later make no `Local` (A2), so they behave as today.
- **Pattern `let`s** (`patlet.rs`) go through the one `define`; their
  components are projections of a hidden `let`, shown by value.
- **Not read:** the 28 raw matches above; `lift.rs` beyond `spine`,
  `draft_with`, `admitted_call`, `proof_captures` and `unrefine`'s
  signatures (its 40 uses of `draft.lets` were counted, not followed);
  `rewrite.rs`, `cases.rs` and `matching/as_written.rs` bodies (classed
  as occurrence searches from their docs and callers); the tactics'
  own read-backs (`omega`, `ring`, `walk`, `auto`, `derive*`, about 180
  calls), which pass no scope and so open.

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

### 4.1 Stage 0 verdict (SW-7427, 20 Dec 2026)

**The design as drafted fails stage 0's stop line; with the four
amendments of 2.4.1 it passes.**

- *"A site where scope can't be decided at read-back time."* As drafted,
  that is every site: a read-back has a level and no context, levels are
  reused, and values outlive their `let` in at least 20 stores (A1,
  2.4.3). With an identity on the reference and a scope passed by the
  callers that want names, it is decidable at every site, and a site that
  passes nothing behaves as today.
- *"Over about 80 sites."* About 25 need a change, plus up to 28 raw
  matches not read: over the predicted 40 at worst, under 80.
- The amendments change the representation and the order of work, not
  the end state the questions describe. The one new thing for Matt is
  the question added in section 5.

What changes in the stages **[estimated, from this reading; none
measured]**:

| Stage | Change | Model, time |
|---|---|---|
| 1 | As planned, with A1 to A3: `Local` holds an identity and today's slot value, no spine; `force`, `force_solved` open it and a new entry stops at it; folded read-back takes an optional scope; conversion by identity; `Rebuild`, `Unchanged`, `substitution_reach` arms. Still made by nobody, hashes identical. | Opus, 2 h (was 90 min); Fable review |
| 2a | `Ctx::define` makes `Local`s behind a flag; the context carries the scope; messages and same-context annotations pass it. Every other reader opens. Read the 28 raw matches. Add a count of opens by entry point (an environment switch), and report it for SW-7351's probes: it says which readers 2b and 2c are worth. Prediction: no example changes but in message text; the `t20 = 0` probe prints a message; the match chains' times roughly unchanged. Stop line: any accepted example refused. | Opus, 90 min |
| 2b | A4 (spines, `solve`, `rename_in`), and refinement keeping names (`refine_in`, `untouched.rs`). Prediction: solutions and refined contexts linear in the `let`s; terms the same or smaller. Stop line: any accepted example refused, or a term larger. | Opus, 2 to 3 h; Fable review of A4 and of the `core/check.rs` change |
| 2c | One reader per lane, chosen by 2a's counts: helper types (re-create the `let`), then each occurrence search. The draft's "chain at 100 lines under 0.5 s" belongs here, not to stage 2 as a whole, and depends on the new question. | Opus, 1 to 2 h each, about four |
| 3 | Remove the zonk's `refold` after 2b; `around` after lifting keeps names; `value_forms` only if no search still needs it. `Ctx::deferred` stays (A3). About 400 lines, not 600. | Opus, 90 min |
| 4 | Unchanged in aim. The kernel's `let` exits and refinement need this same audit for `core/check.rs` first; A2 means only the kernel context's own `let`s fold, which is the measured case. | Opus, 2 h, after a Fable paper step of about 30 min |

The savings predicted in the Summary were for the whole class. After
this audit the part that is by construction is messages, solutions,
refinement and conversion; the match chains wait for 2c. Measure after
2a before building 2b and 2c.

#### Measured opens (SW-7428, 20 Dec 2026) **[measured]**

`STITCHWORT_OPEN_COUNTS=1` (`docs/testing.md`, env table; the tables print
with `check --timings`) counts, per reader, the glued calls forced to their
unfolding and the nodes each read-back wrote. A *scope* is a label set by
the elaborator's reader for its duration (`zonk refold`, `value_forms`,
`match`, `lift around`, `share_lets`, `unify`, `kernel`, `rewrite`,
`cases`, `lift draft`, `lift captures`, `lift unrefine`); an *entry* is the
read-back function and the line that called it. Counts go to the innermost
scope, so `match` means "inside the `match`'s own check, outside every
scope listed", and `(unscoped)` is everything else. **Limits:** today a
`let` slot holds a plain value, with nothing to mark that it came from a
`let`, so "opens of a `let`" cannot be counted; the count is of glued calls
opened and of nodes written, which is what a folded `let` would have saved
or not. In the `g t t` chains `g` is a parameter, so no call is glued and
there are no opens at all: only nodes written say anything. Every figure
below is the probe minus `dupmatch_1` (a one-`let` file; the base run is
about 25,000 opens and 123,000 nodes, in loading Std and the kernel), one
run each, binary built from this lane, `STITCHWORT_JOBS=2`, `--no-cache`.
The probes are SW-7366's generators (`gen3.zsh`; `match_N` is SW-7351's
`let`s bound to `match`es).

Nodes written, by scope (opens in brackets where non-zero):

| Probe | `value_forms` | `match` | outside any scope | all |
|---|---|---|---|---|
| `match` chain, 20 | 1,844,659 (7,335 opens) | 3,146,618 | -77 | 4,991,337 |
| `match` chain, 40 | 14,617,659 (111,970 opens) | 3,148,728 | 43 | 17,766,727 |
| 20 `let`s, `match` on a `Bool` | 371,115 | 0 | -128 | 370,979 |
| 40 `let`s, `match` on a `Bool` | 971,355 | 0 | -108 | 971,239 |
| 20 `let`s, `match` on `t20` | 500,230 | 5 | -153 | 500,059 |
| 40 `let`s, `match` on `t40` | 1,300,490 | 5 | -133 | 1,300,339 |
| 20 `let`s, `p: t20 = 0` (message) | -36 | -11 | 1,999,821 | 1,999,746 |
| 20 `let`s, `p: t20 = u20` (true) | 1,569 | -11 | -142 | 1,388 |

By entry, the large rows (nodes written; read-backs; capped):

| Probe | Scope > entry | Nodes | Read-backs | Capped |
|---|---|---|---|---|
| `match` 40 | `value_forms` > `quote_as_written` (`fold.rs:482`) | 12,434,146 | 3,453 | 1,134 |
| `match` 40 | `match` > `quote_folded_at_most` (`messages.rs:1376`) | 3,147,804 | 537 | 0 |
| `match` 40 | `value_forms` > `quote` (`messages.rs:1252`; 111,974 opens) | 1,091,171 | 2,258 | 0 |
| `match` 40 | `value_forms` > `quote_folded` (`fold.rs:494`) | 1,092,850 | 2,297 | 0 |
| `match` 20 | `value_forms` > `quote_as_written` | 1,175,366 | 973 | 84 |
| 40 `let`s, `Bool` | `value_forms` > `quote_as_written` | 889,574 | 254 | 84 |
| 40 `let`s, `t40` | `value_forms` > `quote_as_written` | 1,185,971 | 295 | 112 |
| `p: t20 = 0` | (unscoped) > `quote_as_written` (`checking.rs:2554`) | 2,001,727 | 369 | 1 |

What this says:

- **`value_forms` is the reader.** Under `refold` it writes all of the
  nodes in the four `Bool`/`t{N}` chain probes, 37% of the `match`
  chain's at 20 lines and 82% at 40, and all of its net opens (+7,335 of
  +7,327 at 20, +111,970 of +111,962 at 40; the kernel's -8 is run
  noise). Almost all of it is the as-written form (`quote_as_written` at
  `fold.rs:482`), read back for each `let` against each solution, and a
  third of its read-backs hit their cap (1,134 of 3,453 at 40 lines). The
  other two (`quote_folded`, `quote`) are the folded and unfolded forms of
  the same value; the unfolded form is the only one that opens calls, and
  111,974 opens in 2,258 read-backs is about 50 calls each.
- **The `match` generalisation is the second, and does not grow.** Its
  folded read-back with `FOLDED_NODES` as its cap (`messages.rs:1376`)
  writes 3.15 M nodes at both 20 and 40 lines: it is cut at a cap, not
  by size, and is the match chain's other cost at 20 lines (63%). Which
  value it reads back is not shown by this count; stage 2a keeps names
  only where a caller passes a scope, and this caller does not, so it is a
  2c candidate.
- **Lifting (`lift around`, `lift draft`, `lift captures`, `lift
  unrefine`), `unify`, `rewrite`, `cases`, `share_lets` and the kernel**
  write under 1,200 nodes net in every probe (`unify` and the kernel
  open 5,428 and 7,090 calls, all in the base run). They are not where the
  let-chain probes spend their time; `lift around` opens 4 calls and
  writes none. That is a measured answer to "which readers are worth a
  stage 2c lane": `value_forms` first, the `match` goal's folded
  read-back second, nothing else yet.
- **An error message is its own reader.** `p: t20 = 0` writes 2.0 M
  nodes at `checking.rs:2554`, a single capped `quote_as_written` of the
  statement, the "too large to write out" failure of 1.2. Display
  keeping the name (Q4) removes it; nothing in 2b or 2c does.
- The zonk's own read-back (`quote_as_written`, `zonk.rs:414`) is
  small: 9,498 nodes in 4,732 read-backs in the base run, 84 more at
  20 lines, 164 at 40. The refold search it runs is the reader above.

Reproduce: `STITCHWORT_OPEN_COUNTS=1 STITCHWORT_JOBS=2 stitchwort check
--no-cache --timings Match40` in a folder holding `gen.zsh`'s output.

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

- **D4140, from stage 0: go ahead on the narrower
  promise?** The problem: the draft said keeping names in values ends
  the whole class of blow-ups. The audit found that three kinds of
  reader must still open a `let` to stay correct: the types of generated
  helpers, searches for where a value occurs (`match` on a computed
  value, `rewrite`, `cases`), and normal forms. The change: build stages
  1, 2a and 2b, which make messages, solved unknowns, case-split
  refinement and comparison linear by construction, then measure which
  of the remaining readers the slow probes actually spend their time in,
  and change those one at a time (2c), each with its own stop line. What
  it should do: messages name the `let` and stop failing at 20 `let`s
  after 2a; the 100-line chain's 32 s moves only with 2c
  **[estimated]**. Nothing the language accepts changes at any stage.
  **Rec: yes, with the measurement after 2a deciding how much of 2c is
  built.** A 2c step that makes `match` or `rewrite` treat `x` and its
  value as the same occurrence is user-visible automation behaviour and
  would come back as its own question.

## 6. Not done

- Stage 0's audit (SW-7427) is in 2.4 to 2.6 and 4.1; what it did not
  read is listed at the end of 2.6. The three related proposals were
  read for their summaries, readers' tables and the sections cited, not
  in full.
- What other checkers do (`let.md` §3 has sources for the typing rule)
  was not re-checked for the folded representation; no claim about them
  is made here.
- The 200- and 500-line probes were not run (over the three-minute
  limit), and each probe ran once.
- Probes: the session scratch folder, `SW-7366/` (`gen.zsh`, `gen2.zsh`,
  `gen3.zsh`, `run.zsh`, each probe's `out.log`).
