# Readers of a closure's body as written: make them ask what it means (SW-7342)

**Status:** survey and proposal, 19 Dec 2026. No code changed. Follows
[kernel-unchanged-closures.md](kernel-unchanged-closures.md), section 8
("Why not the elaborator too"), which found the problem and left it here.
Statements marked **[probed]** were checked with main's release binary
(`db0675b6f1`); **[read]** come from reading the code and were not run.

## 1. The problem

A hypothesis `h: (e: P) → Q` is held as a value: `P`, and a closure (an
environment and a body term) for `Q`. Several places in the elaborator
decide something by looking at that body term as it happens to be written,
most often `closure.body.mentions(0)`: "does `Q` mention the proof `e`?".

The body's spelling is not stable. When a proof enters a branch of a
`match`, the elaborator reads every hypothesis's type back and evaluates
it again, and a body read back is beta-normal (applied lambdas are
computed away; calls of definitions stay folded). So the same hypothesis
can have a body that mentions `e` before the first `match` and one that
doesn't after it. What `cases` does with it then depends on whether a
`match` happens to stand above, not on what the hypothesis says.

**[probed]** The smallest case, where `Q` is written as a function applied
to `e` that ignores it:

```
-- fails: "`h: b → n = 0` is a rule `cases` doesn't apply"
theorem outB ∀ (b: Bool) (n: Nat) (known: b = True)
    (h: (e: b = True) → ((x: b = True) => n = 0) e): n = 0 := cases

-- passes: the same hypothesis and the same `cases`, under a match on an
-- unrelated `c`
theorem inB ∀ (c b: Bool) (n: Nat) (known: b = True)
    (h: (e: b = True) → ((x: b = True) => n = 0) e): n = 0 :=
  match c with
    | True => cases
    | False => cases
```

The failing one's message prints the hypothesis as `h: b → n = 0`, a
plain implication, while declining to use it as one: the printer already
reads the meaning, and the decision reads the spelling.

The difference only runs one way. Normalising can remove a mention and
never add one, so a hypothesis is at worst skipped before a `match` and
used after it; never the reverse.

How often user code meets it: a user rarely writes a redex in a
hypothesis, but generated statements do (a motive applied, a `∀` over a
collection expanded, a definition's parameter filled in by a tactic). No
case in the repo is known; none was searched for (a whole-project sweep
is outside a paper lane).

## 2. The readers, one by one

| # | Where | What it decides | Inside/outside difference | Kind |
|---|---|---|---|---|
| 1 | `cases.rs` `apply_guarded` | whether `h: P → Q` with `P` an equation adds `Q` as a fact | **[probed]** yes | what automation finds |
| 2 | `cases.rs` `apply_to_part` | the same for other premises, chained | **[probed]** yes | what automation finds |
| 3 | `literal_facts.rs` `prove` | whether an `auto` goal is `x = lit → Void` | **[probed]** none seen | what automation finds |
| 4 | `walk/mod.rs` `done_rest` | whether an operation's rest is `y => Done y` | **[read]** possible | which route the walk takes |
| 5 | `matching/untouched.rs` `closure` | which variables a type can mention | **[read]** speed only | a shortcut, same result |
| 6 | `check/apply.rs` `explicit_arg_checked` | whether an unsolved `_` proof is reported at once | **[read]** possible | when an error is reported |
| 7 | `cost.rs` `bounded` | refuses a `Cost.O` statement about a dependent function | **[read]** possible | accept or refuse |
| 8 | `lint.rs` `is_dependent_function` | holds back the "write it as `f ∘ g`" hint | **[read]** possible | a hint |

Core's `Closure::apply_lazy` (`value.rs`) reads the body the same way,
but only to skip computing an argument nobody looks at; either answer
gives the same value. It stays.

### 2.1 `cases`: a guarded fact (`apply_guarded`, `apply_to_part`)

**Decides.** For each visible hypothesis `h: (e: P) → Q`: if `Q`'s body
mentions `e`, skip it. Otherwise, when `P` holds here (its sides compute
equal, or a hypothesis or part of one states it), add `Q` as a fact.
`apply_to_part` repeats the test at each binder of `a → b → c`.

**Probes.** `outB` and `inB` above for `apply_guarded`. For
`apply_to_part` (premise a plain proposition `p`), **[probed]**:
`partOut ∀ (p: Prop) (n: Nat) (hp: p) (h: (e: p) → ((x: p) => n = 0) e):
n = 0 := cases` fails, and the same under `match c with` passes. Where
`cases` makes the split itself, **[probed]**: `splitB ∀ (b: Bool) (n:
Nat) (hb: (e: b = True) → ((x: b = True) => n ≤ 3) e): (b ∧ 4 <= n) =
False := cases` passes, because the split re-read `hb` before it was
looked at.

A call that drops its argument is skipped on both sides, **[probed]**:
with `def Keep [q: Prop] (p: Prop) (e: q): Prop := p` and `h: (e: b =
True) → Keep (n = 0) e`, `cases` fails before a `match`, under one, and
after its own split. A read-back keeps calls folded, so the mention
survives. That is consistent, but it is still spelling: `Keep (n = 0) e`
is `n = 0`.

**Replacement.** One shared helper, say `constant_codomain(cx, closure)
-> Option<Value>`:

1. if the body doesn't mention variable 0, answer as today (the common
   case, and free);
2. otherwise apply the closure to a fresh variable, read the result back
   the way a branch entry does, and ask whether the fresh variable
   occurs. If not, the answer is that read-back evaluated.

This gives everywhere the answer that a hypothesis gets today under a
`match`. It finds **the same or more**, never less: step 1 accepts all
that the test accepts before a `match`, step 2 accepts what it accepts
after one.

**Cost.** Step 2 runs only for function-typed hypotheses whose body does
mention its argument, which includes every `∀ (x: A) => P x` in scope, at
every node of a `cases` tree. Two things keep that small. Both `cases`
sites go on to require a premise that is a proposition (`Eq`, or
`premise_kind`); testing the premise first, which is a look at one forced
value, leaves only hypotheses of the shape `(e: proof) → something
mentioning e`, which are few. And the answer for a hypothesis can be kept
with it until its type changes. I expect no measurable time, but that is
an estimate: the build lane counts step-2 calls and nodes read on one
`tools/fmt` namespace and reports them.

### 2.2 `auto` for `x ≠ lit` (`literal_facts.rs`)

**Decides.** Whether the goal is `(h: x = lit) → Void` with `Void` not
depending on `h`; then it builds the proof from the catch-all's mark.

**Probe.** **[probed]** No difference found. `let p: (e: n = 3) → ((x: n
= 3) => Void) e := auto` in a catch-all arm passes with no `match`
between; the goal's type reaches `auto` already computed, or another
step of `auto` proves it. The reader is the same code shape, so it gets
the same helper for uniformity; finds the same or more.

The probe did find an unrelated failure in this file's route: see
finding F1.

### 2.3 The walk: an operation performed on its own (`done_rest`)

**Decides.** In `classify`, `Call o k` is "a call of operation `o`" when
`k`'s body is literally `Done (Var 0)`; otherwise it is treated as
`Effect.bind (Call o (y => Done y)) k`, which is the same program by
computation but sends the walk down its bind route (one more step, and a
goal shaped by `bind` instead of by the operation's spec).

**Difference.** **[read]** A rest written `y => (z => Done z) y`, or with
a cast the `bare` helper doesn't strip, is a bind before a `match` and a
plain call after one. Not probed: the elaborator writes `y => Done y`
itself, so a probe needs a hand-built `Call`, and I didn't find one that
reaches `classify` in the time.

**Replacement.** Apply `k` to a fresh variable, force the result, and
test that it is `Done` of that variable. One application per operation
classified; finds the same or more plain calls.

### 2.4 Types a `match` needn't read (`untouched.rs`)

**Decides.** Which hypotheses' types certainly don't contain the
scrutinee, so the generalising `match` can skip reading them back. It
collects the variables a value can mention, and for a closure it takes
the body's free variables as written and looks those up in the
environment.

**Difference.** **[read]** A body as written mentions at least what its
normal form does, so this errs towards "may mention", which only costs a
read. The module's argument is that the `match` built is exactly the one
built when every type is read; spelling changes how many reads are
saved, not the result. **No change proposed.** (But see finding F2: one
place where it may err the unsafe way.)

### 2.5 An unsolved `_` proof reported early (`check/apply.rs`)

**Decides.** A proof argument written `_` that neither a later parameter
type nor the result mentions can never be worked out, so the error is
raised at once, marked certain, instead of once per retry of the
enclosing calls.

**Difference.** **[read]** With a codomain that mentions the argument
only as written, the early report is missed; the error still comes, later
and possibly after a different one. This shows only on programs that
fail, as which message comes first. The helper fits; a semantic answer
reports early in the same or more cases. Low value on its own.

### 2.6 `Cost.O` statements (`cost.rs`)

**Decides.** `bounded` refuses a function whose later types depend on a
parameter: "the type of what follows its parameter `x` depends on it".
Then it applies the codomain to a placeholder.

**Difference.** **[read]** A type that mentions the parameter only as
written (`(n: Nat) → ((k: Nat) => List Nat) n`) is refused with a message
that is false for it. The function's type usually comes from a
definition's signature and is never re-read, so inside and outside agree
here in practice; the defect is the false refusal. With the helper it
**accepts the same or more** statements.

### 2.7 The composition hint (`lint.rs`)

**Decides.** The hint to write `x => f (g x)` as `f ∘ g` is held back
when `f` or `g` is a dependent function, since `∘` takes plain ones.

**Difference.** **[read]** A function whose type mentions its argument
only as written keeps the hint back. Whether `f ∘ g` then checks depends
on the unifier solving `∘`'s result type against that codomain; not
probed. With the helper the hint fires in the same or more places, so
this one needs the standing sweep for new hint firings, and a check that
the suggested `f ∘ g` does check in a redex case before it is switched.

## 3. End state

**One question, asked one way.** "Does this function type's result
depend on its argument?" is answered by one helper in the elaborator,
which answers from meaning (section 2.1's two steps), and every reader in
the table except `untouched.rs` calls it. `done_rest` asks its own
question the same way: apply, force, look. No reader outside
`untouched.rs` and `apply_lazy` looks at `closure.body` directly, and a
small source test keeps it so (a grep-style test over `crates/elab/src`
with those two files allowed).

**What "meaning" is: two levels.**

- **Level 1, computed through.** The body after its applied lambdas are
  computed, calls left folded: exactly what a hypothesis looks like after
  a `match` today. This makes every proof behave as it would under a
  `match`. `outB`, `partOut` start to pass; `Keep (n = 0) e` stays a rule
  `cases` doesn't apply. This is my recommendation.
- **Level 2, by definition.** `Q` doesn't depend on `e` when `Q` at two
  different fresh proofs is equal by the checker's own comparison. That
  unfolds `Keep`. But comparison ignores proofs, so for a premise that is
  a proposition almost every `Q` passes, including `(e: i < xs.length) →
  xs.at i e = 0`. In effect `cases` would apply any hypothesis whose
  premise it can prove, taking the fact at the proof it found. That is a
  real widening of what `cases` does without being asked: today such a
  hypothesis is "a rule `cases` doesn't apply: `cases then byFacts`". It
  is a feature in its own right, with its own cost (more facts added,
  more restarts of a case) and its own question for Matt (D question 2).

**Narrowing (D3688).** Neither level makes any automation find less:
each accepts everything accepted today before a `match` and everything
accepted after one. The opposite repair, keeping bodies as written across
a `match` so that inside matches outside, **would be a narrowing**:
`inB`, `partIn` and `splitB` pass today and would stop. That is what
extending SW-7338's unchanged closures to the elaborator would do without
this change first, which is why this change comes first. It is not
proposed.

**What can change for existing code.** A proof that passes today keeps
its hypotheses' answers under step 1, so facts found today are still
found. A hypothesis newly usable before a `match` adds a fact that wasn't
there, which can change the proof term `cases` builds (so a hash) and,
in principle, how long a case takes. I expect no existing proof to
change, since the affected shape is rare; the build lane re-records the
hash snapshots and reports any that moved.

## 4. Plan

| Stage | What | Model | Agent time |
|---|---|---|---|
| 1 | The helper; `apply_guarded`, `apply_to_part`, `literal_facts` use it, premise test first. `examples/accept` file from section 2.1's probes (`outB`, `partOut` fail before, pass after; `inB`, `partIn`, `splitB` pass throughout; the `Keep` forms pinned in `examples/reject` as today's level-1 answer). Counts of step-2 calls on one `tools/fmt` namespace. `docs/syntax.md` "cases": one sentence. | Opus (tactics are core, D2506) | 30 min |
| 2 | `done_rest` by application; `apply.rs`, `cost.rs` on the helper, each with its small test (a `Cost.O` statement over a redex-typed function accepted). The source test that no other file reads `closure.body`. | Sonnet | 25 min |
| 3 | `lint.rs` on the helper, after checking the suggested `f ∘ g` checks in a redex case; sweep for new firings. | Sonnet or DeepSeek | 15 min |
| 4 | Only if D question 2 is yes: level 2 for `cases`, as its own design note first. | Fable note, Opus build | note 25 min |

Stages 2 and 3 don't depend on each other. After stage 1, SW-7338's
closure-keeping may be extended to the elaborator without changing what
`cases` finds, should a profile ever ask for it.

Tests for the lanes are the named examples above and the hash snapshots;
nothing broader.

## 5. Findings

**F1. `auto` for `n ≠ 3` fails in the second branch of a nested `match`
[probed].** Not a body reader, but found by the probe of 2.2, and it is
an inside/outside difference in the same file's route:

```
import Std (Nat, auto)

def plainIn (c: Bool) (n: Nat): Nat :=
  match n with
    | 3 => 0
    | _ => (let p: n ≠ 3 := (match c with
      | True => auto
      | False => auto); 1)
```

`E-TYPE-MISMATCH` at the `False` arm's `auto`: "`Trivial` builds a
`Unit`, but the expected type is `(match …) n`". The `True` arm is
accepted, and swapping the arms' order still fails at `False`. So
`literal_facts::prove` judged `n` apart from `3` (its `differs` check
passed) and built the proof, and the check of that proof didn't see the
mark in that branch. A bug ticket; the fix carries this as its test.

**F2. `untouched.rs` may miss a variable used only as a scrutinee
[read, not probed].** `Term::mentions` counts `Term::Case(i, ..)` and
`Term::NumCase(i, ..)` as occurrences of variable `i`, because the
scrutinee is an index, not a `Var` subterm. `untouched.rs`'s `closure`
collects only `Term::Var`. A closure whose body matches on a captured
variable and mentions it nowhere else would be judged not to reach it,
and that errs towards "needn't read", the unsafe way for the module's
argument (the kernel still checks the result, so the risk is a `match`
that fails to generalise, not soundness). Such bodies are uncommon in
hypothesis types, since a `match` is lifted to a definition and a call's
arguments are walked. A small ticket: add the two forms, with a unit
test.

**F3. The `cases` message contradicts itself [probed].** "`h: b → n = 0`
is a rule `cases` doesn't apply" for a hypothesis printed as a plain
implication (section 1). Stage 1 removes the case.

## 6. Decisions for Matt

**D____ (1): make `cases` and `auto` judge "is this hypothesis a plain
`P → Q`" by what it computes to, not how it is spelled? [rec: yes]**
The problem: the same hypothesis is used by `cases` under a `match` and
refused before one (probed: `outB` fails, `inB` passes). The change:
stages 1 to 3, level 1. What it should do: `cases` finds the same or
more everywhere, never less; no existing proof is expected to change
(estimated, the lane reports hash changes); a `Cost.O` statement and the
`∘` hint stop being refused on spelling.

**D____ (2): should `cases` go further and apply any hypothesis whose
premise it can prove, even when the conclusion mentions the premise's
proof (`(e: i < xs.length) → xs.at i e = 0`, or `Keep (n = 0) e`)?
[rec: not now]** The problem: level 1 still calls these "a rule `cases`
doesn't apply". The change: level 2, a design note first (stage 4). What
it should do: fewer `cases then byFacts`; the cost is more facts per case
and slower cases, unmeasured. I recommend waiting for an AoC or
formatter proof that wants it.

Not Matt's, the orchestrator's: filing F1 and F2, the order of stages 2
and 3, and the models.
