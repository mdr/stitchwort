# The kernel keeps a closure whose environment can't mention the matched variable

SW-7338, 19 Dec 2026, Fable paper lane. Stage 2a of
[SW-7335](../reviews/SW-7335-induct-kernel-remainder.md). No code changed,
nothing built or run: every claim here is tagged **[read]** (seen in the
code), **[argued]** (reasoning from what was read, to be tested by the
build lane) or **[estimated]**.

## Summary

- **The problem.** Entering a branch of a `case`, the kernel substitutes
  the constructor for the matched variable in every value and type in
  scope. `Unchanged`, the test that lets it keep a value it needn't touch,
  refuses every function and function type, so each one is written out and
  evaluated again in every branch: 160,000 re-reads on derived
  `%cases%induct` at 400 constructors, about 0.6 s of kernel time
  (SW-7335, measured and predicted there).
- **The change.** While the kernel is checking (`Machine::kernel`),
  `Unchanged` accepts a `Pi` or `Lam` when every value its closure
  captured passes the same test `Unchanged` already applies (and a `Pi`'s
  domain does). Nothing else changes.
- **What it should do.** The −0.6 s SW-7335 predicted **[estimated, not
  re-measured]**, with the same terms accepted, the same checked terms and
  the same hashes **[argued]**.
- **Scope is narrower than the ticket's title: the kernel only, not the
  elaborator's refinement.** SW-7335 said only display could differ. For
  the kernel that holds. For the elaborator it is false: at least four
  places read a closure's body *as written* (`closure.body.mentions(0)`
  and the like), and a re-read closure's body is its normal form, so
  keeping closures there could change which hypotheses automation uses,
  and so elaborated terms. `substitution_reach` (which only the
  elaborator calls) therefore stays as it is. The measured cost is all in
  the kernel, so nothing predicted is lost.
- **Decisions for Matt: none.** Section 9 says why, and what the
  orchestrator should know before calling it.

## 1. What substitution does to a closure today

**[read]** `refine_branch` (`crates/core/src/check.rs:2074`) calls
`substitute_in` three times (values, types, goal). `Rebuild` walks each
value; a `Pi` or `Lam` falls to `Rebuild::read_back`, which asks
`Unchanged::check`, and `Unchanged::look` answers `false` for both
(`check.rs`, "Read back, a closure's body is evaluated ..."). So the
closure `K = (E, b)` (captured environment `E`, body term `b`) becomes

```text
R = eval(ρ, quote_folded(K))  =  (ρ, b′)
b′ = quote_folded(eval(E ⊕ var(L), b))        L = the context's length
```

where `ρ` is the substitution's environment: `x ↦` the constructor value,
every other level to itself with the context's `Apart` facts
(`identity_in`). `R` differs from `K` in two ways: its environment is the
whole of `ρ`, and its body is `b` normalised (folded: glued calls stay
calls, except one that steps at once, `value::matches_at_once`, which is
forced through).

## 2. The condition

While `g.machine.kernel` is set and erasure is off, `Unchanged::look`
treats a closure as it treats a constructor's fields, with the captured
environment as the fields:

- `Value::Lam(_, _, closure, _)`: look at every value of `closure.env`.
- `Value::Pi(_, _, domain, closure, _)`: look at `domain`, and at every
  value of `closure.env`.

"Look at" is the existing loop, unchanged: each captured value must
itself be accepted, so no variable in it is `x`, every variable has the
context's facts (`known(l)`), there is no `Head::Def`, `Head::Meta` or
`Head::Quot`, no `NatAdd`, no `Zero` or `Succ`-of-a-number constructor, no
`Resumption`, a glued call only while gluing, and a captured closure is
judged the same way, through its own environment. The body term is not
read at all.

Outside the kernel (`kernel` unset: all of the elaborator's
`refine_in`, `substitute_folded` and its calls of the index unifier) the
arm stays `return false`, as today. `substitution_reach` keeps `_ =>
return None` for closures. The two walks "must agree" only where
`refine_in`'s debug assertion compares them, which is the elaborator,
where neither accepts a closure; they still agree.

The switch is `Machine::kernel` rather than a parameter because the
callers are shared: `substitute` is called by `unify_index` for both the
kernel and the elaborator, and `substitute_in` by `refine_branch`,
`check_num_case` and the elaborator's `kernel::substitute_folded`
**[read]**. `in_kernel_modes` already sets `kernel` for every admission
function, and `value::eta_fields` already uses it for the same purpose
("a mode that changes what the elaborator's values look like but must
leave the kernel's evaluation as it is").

## 3. Why it is sound

Soundness needs one fact: a kept value is convertible with what
substitution would have made. As `Unchanged`'s doc says, that needs only
"no variable in it is `x`"; the other conditions are there to make the
result the same value, not just a convertible one.

**A closure mentions `x` only through its environment [read, argued].**

- A closure's body is a term under one binder whose free de Bruijn
  indices are index 0 (the binder) and indices into `E`; evaluation reads
  a variable as `env.var(ix)` and nothing else (`value.rs`, `Term::Var`).
  The body has no way to name a *level*: levels exist only in values.
  When the closure is applied later, in any context, its body is
  evaluated in `E ⊕ argument`. The context it is applied in contributes
  only the argument. So a body's free indices reach `x` only if a value
  stored in `E` mentions `x`.
- The other leaves of a term are closed: `Def`, `Data`, `Ctor` and the
  natives name globals. A glued call made from the body is its closed
  definition applied to arguments evaluated from `E ⊕ argument`, which is
  how `Unchanged` already judges a call ("judged by its arguments").
- `Term::Meta`: the kernel evaluates with `NoMetas`, so it is an inert
  constant. (For the record, the elaborator's solutions are closed
  values, "functions of the variables in scope where the metavariable was
  created", `elab/src/state/metas.rs`, so this argument doesn't depend on
  the kernel-only scope.)
- A short environment proves nothing on its own: `E` may be shorter than
  `x`'s level and still hold a value that mentions `x` (a closure applied
  to an argument mentioning `x` captures that argument). So the test walks
  the captured values; it never reasons from `E`'s length.
- A `Pi`'s domain is a value, walked like any other part.

So if the walk finds no `Var(x)` anywhere in `E` (through nested
closures, spines, fields and call arguments), the closure denotes a
function in which `x` doesn't occur, substituting for `x` is the identity
on it, and `K ≡ R`. The build lane should confirm one invariant the
argument leans on: no closure's body has a free index beyond its
environment and binder (the kernel refuses out-of-scope variables,
`E-MALFORMED`; the guard `if ix <= c.env.len()` in `value.rs`'s closure
hash looks defensive, but should be explained or removed from doubt).

**The same trade as a glued call that steps at once.** `Unchanged`
already keeps a value that substitution would have rebuilt differently
but equivalently: a glued call that steps at once stays the call, where
the re-read would be its unfolding. A kept closure is the same kind of
thing one level up: a suspended computation left suspended. In both, the
kept value forces to what the re-read one does.

## 4. Why the kernel's results are identical, not just convertible

What the kernel produces is a verdict, a checked term, and (on failure) a
message. Taking each:

**Verdicts [argued].** Every use of a context entry inside the branch
goes through evaluation, application or `conv`. `K` and `R` are
convertible and `conv` respects that, so every comparison answers the
same. `conv`'s shortcut for one closure met twice (same environment and
body by address) fires more often with `K` kept, which only skips work.
The exception is the resource limit, section 6.

**Checked terms and hashes [argued].** The kernel puts a read-back into
a checked term in one place, `Term::Eq`'s type in `infer`, read back
unfolded (`quote`) (`check.rs`, "Read-backs that keep calls"). `b′` is
`b` after reduction steps only (no eta), so `K` and `R`, applied to the
same fresh variable, are two values with one normal form, and `quote`
computes the normal form. The modes that could make two read-backs of
one value differ (gluing, the transparency set) are fixed for the length
of one check: the context, and every closure kept in it, is gone before
`admit_group` restores them. So the checked term is the same term and no
hash moves. For the folded read-backs that are used up inside the kernel
(a case's goal, `sort_of`, the next substitution), the property needed is
that evaluating a folded read-back and reading it back folded again gives
the same term; the kernel already relies on it at every branch (the goal
is read back folded once and evaluated per branch).

**Nothing reads a body as written [read].** In `crates/core`, the only
readers of `closure.body` outside evaluation are the same-closure
shortcut and its hash (`value.rs`), `step.rs` (running programs) and
`reference.rs`. None decides anything from the body's syntax during
checking. This is exactly what fails in the elaborator (section 8).

**`Apart` facts, numbers, definitions.** These are why the walk applies
the full existing test to captured values rather than only "not `x`": a
captured `Var(l, k)` with stale facts, a `Zero` constructor, a folded
definition are all values the re-read would have rebuilt differently, and
the walk refuses them as it does at the top level, so the closure is
re-read as today.

## 5. What a user could see

Only `quote_shown` tells `K` from `R` (`Unchanged`'s doc: "`quote` reads
back the same term, but `quote_shown` doesn't"). `quote_shown` writes a
call that steps at once as its *one step*; `b′` stores it forced through.
`quote_shown`'s own example: `if True then concatenate a b else 0` is
shown as `concatenate a b`, while its folded read-back is whatever
`concatenate a b` computes to.

With the kernel-only scope, the display in question is the kernel's own
messages (`Ctx::show`, `pretty::value_for_message`), raised while
checking inside a branch, that print a function-typed hypothesis's type
or a value holding a function whose environment is clean. Today such a
type prints inside a branch with those calls computed through; after the
change it prints as it does outside any branch, as written with one step
taken. Three things make this a corner:

- a kernel message of this kind is reached only when a term the
  elaborator or a generator built is refused by the kernel, which is a
  bug in that generator, not ordinary use;
- it needs a call that steps at once inside a function type bound before
  the matched variable;
- the new text is the more consistent one (the same hypothesis no longer
  prints two ways).

Goals, hovers, hints and every elaborator diagnostic are untouched: they
are built from the elaborator's own context, whose refinement doesn't
change. **[argued from the read code; no probe was run.]**

Not visible, but worth knowing: `--timings` step counts for kernel checks
change (section 6), and `STITCHWORT_ENV_METRICS` "values copied" falls.

## 6. Resource limits

`Unchanged::look` charges no budget steps; the read-back it replaces
did. So steps fall at each branch. Afterwards a kept closure's body is
evaluated from `b` each time it is applied, as it is for every closure
outside a branch, where `R` would have evaluated the already normalised
`b′`. A body holding a costly closed computation, applied many times
inside the branch, could therefore cost more steps than today. So this is
not strictly "counts only go down": a check within a hair of its budget
could move either way. Expected in practice: down, by a lot on wide
matches and by nothing measurable elsewhere **[estimated]**. The build
lane reports kernel steps before and after on its probes and re-records
any pinned step count it moves, saying so.

## 7. Cost of the walk

**Per substitution, by address, with a memo for both answers.** An
environment (`value/closure_env.rs`) is a node: shared full blocks of 32
values, and its own tail of 1 to 32 **[read]**. The walk adds three kinds
of key to `Unchanged`'s sets, alongside fields and spines:

- the node's address: every closure sharing one environment (after
  SW-7335 stage 1, every closure one substitution re-read shares `ρ`) is
  looked at once;
- each block's address: a block is shared by every environment built on
  the one that filled it, so the 400 case types of the probe look at 13
  blocks once, not 400 times;
- nothing for the tail, which is owned by its node.

`closure_env.rs` needs a small read-only accessor for this (the blocks as
slices with their addresses, and the tail); all index arithmetic stays in
that module.

**A memo for "unclean" is required, not optional.** Today `Unchanged`
forgets what it saw in a value it turns down. For environments that would
be a regression: after one refinement every re-read closure shares `ρ`,
which holds every variable, so at the next split on an older variable
each of k closures would walk `ρ` (and any large value in it) up to the
first `Var(x)`, k times. Within one substitution `x` is fixed, so "this
node or block holds something refused" is a fact that can be kept: a
`dirty` set of addresses, never cleared. To know which nodes a refusal
belongs to with a work list, push a marker under each node's or block's
values when it is entered; on a refusal, every marker still on the list
is an enclosing node, and goes in `dirty`. Clean ones are committed to
`seen` as fields and spines are.

**Size [estimated].** On the n400 probe each branch looks at 13 blocks
and 400 tails of at most 32: about 6,800 values a branch, 2.7 M in all,
each a variable compared with `x`; SW-7335 allowed 0.02 to 0.05 s. The
build lane counts values looked at on n400 and reports it; a figure near
32 M would mean the case types don't share blocks, and should be reported
rather than tuned.

**Not proposed now.** (a) A summary cached on the environment node across
substitutions (the highest level it mentions, as `Reach` does), making
each later look O(1): it needs a field in `Node` and care over `Apart`
facts and modes; measure first. (b) Judging a closure by the slots its
body actually uses rather than the whole environment
(`elab/src/matching/untouched.rs` has such an analysis, memoised by
body): it would also keep closures that an earlier refinement re-read
into `ρ`, which this note's test always refuses when `x` was in scope
then. Both are follow-up tickets if a profile asks for them.

## 8. Why not the elaborator too

**[read]** These read a context closure's body as written:

- `elab/src/cases.rs` (`apply_guarded` and the loop after it, two
  places) and `elab/src/literal_facts.rs`: `closure.body.mentions(0)`
  decides whether a hypothesis `(e: P) → Q` is a usable non-dependent
  fact;
- `elab/src/walk/mod.rs` `done_rest`: matches a `Lam`'s body against
  `y => Done y` syntactically;
- `elab/src/matching/untouched.rs`: reads the body's free variables.

A body can mention index 0 as written and not after normalising (a beta
redex, an unfolded definition, a call that steps at once and drops the
argument). Today such a hypothesis is skipped outside any branch and
used inside one (after its re-read); kept, it would be skipped inside
too. That changes which proof term is built, so hashes, and possibly
whether a proof goes through. It is an existing inconsistency, and it may
well be that no code in the repo meets it, but it is not "display only",
so the elaborator's refinement is out of this change. If a profile ever
shows the elaborator's re-reads costing real time, the first step is to
make those readers semantic (apply the closure and ask), in its own
ticket; that one would be Matt's, as it changes what automation finds.

## 9. Decisions

**None for Matt.** Trust: the kernel accepts exactly what it did, by an
argument the review can check (sections 3 and 4), and the change is
covered by the standing rule that kernel changes get a Fable review.
User-visible language: unchanged. Hashes: unchanged. The one visible
effect is the wording of a kernel message in the corner of section 5. I
recommend the orchestrator take it as its own call under D3447
(optimisations with identical results), noting two honest departures
from that rule's letter: section 5's message text, and section 6's
"steps can in principle rise for one program shape". If either seems too
much for D3447, the question for Matt would be: "the kernel keeps
function-typed hypotheses untouched across a match when they can't
mention the matched variable; a kernel error inside a branch may print
such a hypothesis as written rather than computed through; yes?
[rec: yes]".

Narrowing the ticket to the kernel is this note's call on evidence
(section 8); it loses none of the predicted time.

## 10. Tests for the build lane

Named tests only, as the lane rules say; the soundness set is the
exception already agreed for kernel changes (`examples::soundness`, all
of it, by the lane and again by the review).

1. **Kept.** Kernel mode: a context with a `Pi` hypothesis bound before
   `x`, a `case` on `x`; after `refine_branch` the hypothesis's type is
   the same closure (environment and body by address).
2. **Still substituted.** A `Pi` whose environment holds `Var(x)` (bound
   after `x`, or made by applying a closure to `x`) is re-read, and its
   codomain shows the constructor. Same for `x` reached only through a
   nested closure's environment, a call's argument, and a `Pi`'s domain
   (three small cases).
3. **Still re-read for the other conditions.** A closure capturing a
   `Zero` constructor of `Nat`; one capturing a variable with stale
   `Apart` facts (after a `NumCase` default); one capturing a
   `Head::Def`.
4. **Elaborator unchanged.** With `kernel` unset, `Unchanged::check`
   refuses a clean closure, and `substitution_reach` returns `None` for
   it; `refine_in`'s debug assertion still holds on an existing deep-match
   example.
5. **Cross-check (the proof obligation of section 4, tested).** Under
   the `reference` feature or a test-only flag: whenever `Unchanged`
   accepts a closure, also compute `R = eval(ρ, quote_folded(K))` and
   assert `conv(K, R)`, `quote(K) == quote(R)` and `quote_folded(K) ==
   quote_folded(R)` at the context's level. Run it over
   `examples::soundness` and one or two std namespaces with deep matches
   (the lane picks them; not a std-wide run).
6. **Hash snapshots unchanged**: `hash_stability` prelude, examples and
   projects, run and expected to pass without re-recording. A moved hash
   is a stop-and-report, not a re-record.
7. **Guard.** Counting test in the style of SW-7335 stage 1's: a `case`
   with k branches under n function-typed hypotheses does no read-back of
   them (count `Rebuild::read_back`'s re-reads, or closures made, for
   n = k = 40: zero, not 1,600), and the walk looks at each shared block
   once per substitution. A second guard for the `dirty` memo: k closures
   sharing one unclean environment that holds a long list look at the
   list once.
8. **Performance log entry** (D3444): n200, n400, f400 kernel ms, steps
   and values copied, before and after, one quiet run each, from the
   SW-7299 generator. Stop rule: under 0.3 s gained on n400 kernel,
   report instead of tuning.

## 11. `docs/core.md`

Rule 3 of `Case` ("Refinement") describes the substitution by meaning,
which doesn't change. Add after its last sentence:

> The substitution is by value, and an entry that can't mention `x` is
> kept as the same value rather than read back and evaluated again
> (`check.rs`, `Unchanged`). A function or function type is kept when no
> value its closure captured mentions `x` (nor a function type's domain):
> its body, a term, can only reach `x` through the environment it was
> made in. This is the kernel's rule only; the elaborator's refinement
> reads functions back, because parts of it read a function's body as
> written. Kept or read back, the entry is convertible with the
> substituted one, so what is accepted doesn't depend on it.

And in the "Glued calls" bullet, where it lists the read-backs the kernel
only evaluates again ("the values refined on entering a branch"), no
change is needed. `Unchanged`'s doc comment loses its closure bullet for
the kernel case and gains the argument of section 3 in two or three
sentences; `Rebuild`'s list of "every other node" keeps "a closure", now
"kept if `Unchanged` accepts it" like the rest.

## 12. Plan

Estimates are agent time. Assumes SW-7335 stage 1 (one shared `ρ` per
substitution) is merged first; this change doesn't depend on it, but the
measurements do.

| stage | what | model | est. |
|---|---|---|---|
| 2b | `Unchanged::look`'s closure arm under `Machine::kernel`; the read-only accessor in `closure_env.rs`; the `dirty` memo; doc comments; `docs/core.md` text of section 11; tests 1 to 7; perf-log entry (test 8) | Opus | 40 min |
| 2c | Review: section 3's invariant (no body index beyond its environment), section 4's claims against the code (in particular that no kernel path reads a body's syntax, and that modes are fixed for a context's life, including the `Refl`-alone body checked unglued), the cross-check's results, all of `examples::soundness` | Fable | 20 min |

Follow-ups to file, none started by this note: the cached per-node
summary and the by-used-slots test (section 7), each only on a profile;
making the elaborator's four body readers semantic (section 8), which
also removes an existing inside-a-branch/outside-a-branch inconsistency
in `apply_guarded`.

## 13. Not done, and caveats

- Nothing was run. Section 5's "what prints today" is taken from
  `quote_shown`'s and `Unchanged`'s doc comments, not from a probe.
- Section 4's "same normal form, so same `quote`" is an argument, not a
  proof; test 5 exists to catch a hole in it, and a failure there is a
  stop-and-report.
- The readers in section 8 were found by a search for `closure.body` in
  `crates/elab`; `check/apply.rs`, `cost.rs` and `lint.rs` also matched
  and were not read. They don't affect the kernel-only change.
- The 0.6 s is SW-7335's prediction, from one quiet run and one sample a
  probe.
