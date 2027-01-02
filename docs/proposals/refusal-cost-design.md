# What refusing costs, and a design for it (SW-9365)

**Status:** design note, 1 January 2027 (SW-9365, a Fable paper lane). Nothing is built. Read against
`bcfe3f7be7`. It follows [error-retry-cost.md](error-retry-cost.md) (33 sections of mends, "the old note"
below), [retry-cost.md](retry-cost.md), [errors-no-retry-rescues.md](errors-no-retry-rescues.md) and
[postpone-fixed-point.md](postpone-fixed-point.md).

How claims are marked: **[measured]** run for this note with a release compiler built at `9a86be43a1`
(`STITCHWORT_RETRY_METRICS=1`, one job); **[note]** a figure recorded in the old note; **[read]** read in the
code; **[estimated]** my reckoning; **[source]** another system's source or documents, read on the web today.

## For Matt

**The problem.** When a proof is wrong, the compiler tries it again in other ways before it says so. Each
way was added to rescue some right program: 10 of them on 8 December, 43 today [read, `retries.rs`]. On a
wrong proof they all run and all fail. A chain of three parser steps with a wrong last step takes 29.0
million steps to refuse, where the right proof takes 0.28 million: 103 times as many [measured; the right
figure is the old note's]. The body is checked 15 times over, and inside each of those the same calls are
tried several ways, about 7 right proofs' worth a time [measured]. With six steps it is 24 whole checks and
32 times the right proof [note, section 32]; a wrong step below seven pattern `let`s takes 46.7 s [note,
section 33].

We have mended this case by case for a week, mostly by remembering what failed so as not to check it twice.
That has nearly reached its limit. Remembering a failure saves the wrong part. It doesn't save the right
parts around it, and every one of the 15 or 24 whole checks does those again. So the best that more
remembering can reach is "number of whole checks × the right proof", and the six-step chain is already
there.

**What can't be had.** A design that refuses a wrong proof in a small, fixed multiple of the right proof's
cost, and still accepts every program of today, doesn't exist among the five the brief lists. The reason is
short. Today a program is accepted if *any one* of the ways accepts it, and a way shows that it helps only by
being run. Other compilers that refuse quickly either have no ways to choose between (Agda, GHC), and so
refuse programs we accept, or stop trying after a limit (Swift, Idris 2), and so refuse too.

**The change recommended.** One idea does hold by the rules of the logic, not by a careful comparison: *a
finished piece of a proof can't matter to the rest except by being proved*. The kernel never looks inside a
proof and treats any two proofs of one proposition as equal. So where a part of a proof is checked against a
goal with nothing unknown in it, its result is one of two facts: proved, or refused. Keep both facts for the
whole declaration:

- a part that was proved is not checked again in any later way: it is kept as if the user had written it as
  a local lemma;
- a part that was refused, asked the same question under the same rules, is refused at once.

The ways then cost only what lies *between* such parts: the calls that join them.

**What it should do.** A right proof costs what it does now. A wrong one costs each right part once, the
wrong part once for each rule that it read, and the joining code once for each whole check. For the chains
that is an estimated 3 to 8 times less than today, and it no longer grows with depth [estimated; stage 0
counts it before anything is built]. It does not help a mistake in code whose goals are still unknown when
it is checked (section 16's nested laws): that stays as it is.

**Beside it**, two smaller things: retries that exist only because something wasn't known *yet* become
waits, one at a time, each deleting a retry; and a rule for new work, that no new retry may fire on "the
body failed" alone.

## 1. The structure of the cost

### 1.1 The ways, by what the second attempt has that the first lacked

43 sites are counted [read, `retries.rs`, `Site`]; a pattern `let` (`patlet::check_let`), the plain try of
`effects::as_plain`, and two kinds of test body (`test_partial`, `test_fallible`) are retries that aren't counted. They fall into three kinds, and
the kind decides what can be done about a way.

| Kind | What the second way is | Sites |
|---|---|---|
| **I. Something wasn't known yet.** Any order gives the same answer where it gives one | the same code, with more known from the start | `lambda_late`, `late_literals`, `lambda_row`, `row_order`, `rows_joined`, `rows_known`, `retype_total`, `own_calls_in_rows`, `local_retries`, `cost_times`, `tactic_afresh`, the lambda part of `last_check`, the test kinds |
| **II. Another reading or another guess.** Both ways can succeed, with different results; the first is preferred | a different question for everything inside | `pure_first` (plain or run), `match_named` (goal folded or computed), `unfold_path`, `rewrite_shown`, `propagate_failed`, `after_arguments`, `by_variables`, `held_whole`/`first`/`lambda`, `proofs_in_place`, `lambdas_held`, `holes_by_arguments`, `match_apart`, `match_carried`, `match_nested`, `match_laws_first`, `loop_moved`, `dot_notation`, `pipe_as_call`, pattern `let`; whole body: `settle_body`, `variables_body`, `propositions_body`, `checked_further`, `no_fields_taken`, `no_early_looks`, `cases_followed`, the rest of `last_check` |
| **III. For the message only.** It always "fails" | the body once more, to say more | `said_where`, `both_branches`, `closed_arms`, `arms_after_stop.rs` |

`retries.rs` already draws the first line: `Site::first_is_the_programs` is false for most of kind I.

### 1.2 How they nest

Three layers, each inside the one before [read].

1. **Whole checks of a declaration**, one after another (`lib.rs`, the member loop; `retries.rs`, "How many
   whole checks"): for a theorem, with fields taken, without, without early looks; then following `cases`
   or the last check (and once more after it, SW-9270, SW-9289); then `said_where`, `both_branches`,
   `closed_arms`. These add. The message ones have budgets: a quarter of the steps before, or as many.
2. **Whole checks of a body**, nested (`with_local_retries`, `lib.rs:4401`):
   `checked_further(rows_known(rows_joined(propositions_retried(variables_retried(settle_retried(
   local_retries(rows_in_order(body))))))))`. Each runs what is inside it, and again if that failed *and*
   its rule was used anywhere in the body. These multiply: the passes of a body are 1 + the sum of all
   these sites' fires.
3. **Ways at a node**, each over the node's whole subtree. An application has about ten (propagated or not,
   variables first or not, lambdas held, proofs in place, `_`s by arguments, lambda late, literals late,
   dot notation, pipe, plain or run); a `match` in a proof six; a `rewrite` two; a pattern `let` two.

### 1.3 The worst case

Let *P* be the passes of layers 1 and 2, *w* the ways at a node, *d* the depth of the mistake, *n* the size
of the body.

- With nothing remembered: *P* · *w*ᵈ · (work at the mistake). A block of *d* lines is *d* deep: each `let`
  line is a call around the rest.
- Where a failure is remembered (`known_arms.rs`): each level pays its ways once around a failure found at
  once, so about *P* · *d*² to *P* · *d*³ [note, sections 28 and 30: squares and cubes measured].
- The floor of remembering failures: *P* · (the right parts before the mistake). A pass stops at the first
  error, so what it costs is what it checks *successfully* on the way there, and no failure memo saves that.
- *P* itself is at most 2 for each whole-body rule used, times the rounds of `local_retries`, plus layer 1:
  5 [note, section 1.1], 15 [measured below], 18 [note, section 33], 24 [note, section 32].

Measured today on `crates/driver/tests/library/failed_arm_cost/chain.sw` (three steps, the last wrong):
28,958,793 steps, 3.2 s. Fires: `settle_body` 7, `variables_body` 4, `checked_further` 2, `last_check` 1,
so 15 passes; inside them `holes_by_arguments` 85, `propagate_failed` 65, `unfold_path` 29, `pure_first` 6,
none rescuing. That is 1.93 M a pass, against 0.28 M for the right proof: *P* = 15 and about 7 within a
pass. With six steps the old note has 39.96 M for 1.24 M right, in up to 24 ways: 1.3 within a pass. So at
six steps the memos have done what they can, and *P* is all that is left.

On `later.sw` (a wrong test under nested `match`es) no whole-body site fires: `match_named` 22,
`unfold_path` 4 [measured]. Proofs by `match` pay layer 3; chains of lemmas pay layer 2.

### 1.4 Why a mistake pays for every way

A way is started by a failure: of the node for layer 3, of the whole body for layer 2. A failure caused by
the user's mistake looks the same as one caused by a wrong guess. Most gates ask only "was my rule used
somewhere in here?" (`settled` not empty, a variable plan made, a note left, a result of the partial unfold
kept), not "did the failure come of it?". And each rescue is added as one more way, which the rule that
nothing accepted may be refused then makes permanent. So the cost of refusing grows with every rescue. That
is the design fault, more than any one way.

## 2. The old note against today's code

Statements that no longer hold [read]:

| Old note | Today |
|---|---|
| Section 2: "about 190 places take an undo snapshot"; ten retries, in `check.rs` and `lib.rs` at the lines given | about 340 (`grep` for `Snapshot::take` and `undo::attempt`); 43 sites; `check.rs` is split (`check/infer.rs:562` `pure_first`, `check/apply.rs:351` and `:2002`, `check/compare.rs` for nine more) |
| 2.1: after a plain failure "other errors still retry"; the plain way's error is reported | not an error that no run avoids (`unavoidable.rs`, SW-8704, SW-8725); what is told is what the run found, in the plain way's words (`undo::told_by_run`, section 27) |
| 2.2, 2.3, and 3 "Messages": the second outcome stands | of two errors the first is told where it got further (`further::WayTried`, SW-9354) |
| 2.4: an application has two retries | about ten (1.2 above) |
| 1.1, 2.6: three whole-body retries, nested `variables(settle(local))`, "5 on the repro"; "they don't multiply with depth" | eight nested wrappers and up to seven whole checks around them; 15, 18 and 24 passes measured. They still don't grow with depth, but they multiply everything below |
| 2.7: "nothing bounds it short of the 10-billion-step budget" | the budget is still 10 billion (`core/src/budget.rs`), but the message checks, a tactic's further tries (`FAILING_STEPS`) and the long `cases` (`WHOLE_STEPS`) have their own |
| 4 (b), 5, D4011: one memo for a declaration, outliving every pass, with a key that holds the whole-body modes where a failure read them, and `STITCHWORT_SHADOW_RETRY` | not built so. What is built is five stores for one attempt at a body (`KnownArms::clear`): arms, used only in a way that is undone; lambdas, receivers, code that performs (`failing_once`); calls and `rewrite`s given to another (`given_once`); "not a plain value" (`not_plain_once`); tries of `cases` (`cases_failed.rs`). No shadow switch of that name exists; each lane ran its own comparison |
| 4 (b): "no unsolved metavariable anywhere" in a key | `failing_once` and `given_once` compare unknowns by what they are (`cases_failed::Unknown`, `OfType`) |
| 5 stage 2, 6, D4012: retries that rescue nothing are removed; "one way to elaborate each construct where possible" | I found none removed; the list grew fourfold |
| 12: `holes_by_arguments` isn't counted | it is a site, and the leaving out is built (`fallback_with_holes`) |
| 27: "a body that fails is checked six times at most" | that counts layer 1 only, and `retries.rs` lists seven kinds under "at most six"; each holds the passes of layer 2 |

Still true: sections 16 (nothing built; `lambdas_held` is as it was, and its question to Matt is open as far
as the note says), 17, 28 to 33. Section 12's `paidKeeps` has no later measurement.

## 3. The five designs

### (a) One pass that postpones

What each kind would become:

- **Kind I: a wait.** This is what Lean and Agda do (section 4). A lambda waits for its type; a row is a
  constraint solved at the end; a helper is admitted when it is needed, not after the body has failed. Each
  one done deletes a site. The obstacle is known: other retries go by the failure, and a wait hides it
  ([postpone-fixed-point.md](postpone-fixed-point.md): part (b) was stopped for that, D2140). So a wait may
  only replace a failure that no retry around it acts on, or the retries around it must go first.
- **Kind II: can't be.** Postponing chooses nothing. Where both readings can succeed, the program means the
  first that does, and only trying says which. `settle_body` guesses a type argument that unfolding could
  give otherwise (`Ph Nat 0` against `Ph Char 0`); `match_named` gives the arms another goal, and a
  `rewrite` in an arm finds other places in it; plain or run gives another term.
- **Kind III**: nothing to postpone.

So (a) is a way to delete kind I, not a design for the whole.

### (b) Retries at the smallest part, its outcome reused

What makes a part's outcome depend on what is around it [read, from what `known_arms.rs` compares]: unknowns
in its goal or in scope; unknowns of outside that it solves; checks from outside that wait and wake in it;
the rules in force; what it leaves besides a term (helpers, notes for a later check, counts of steps, what the
editor shows); and its *term*, which later types may mention.

In a program the term matters, so a part's outcome can't be cut loose. In a proof it doesn't: rule I makes
any two proofs of a proposition equal, rule F keeps a proof from computing while checking
(`docs/core.md`), and the unifier follows both (`unify/mod.rs:233`). A part of a proof whose goal and scope
hold no unknown can solve nothing outside itself. What is left of the list is the rules in force and the
side notes, which are compared or forbidden today. This is the design recommended: section 5.

### (c) Deciding from the first failure

How far it went: an unknown name and a `_` nothing can settle are certain errors and end the declaration
(`undo::fatal`); errors about a receiver, and an argument of another data type, skip the run
(`unavoidable.rs`); `holes_by_arguments` and `propositions_body` are left out where the second attempt
would be the first again (section 12, SW-8883).

The general form would be "this mismatch is forced": both types hold no unknown, differ at a head that can't
unfold, and were reached with no guess. It covers mistakes in programs, which are cheap already (57.6 M
steps for 1,000 wrong definitions [note, section 29]). It doesn't cover proofs: a goal after a `rewrite` or
a `match` is the product of a search, and another way searches another form of it. That is exactly what
`unfold_path` and `match_named` rescue. Section 16 found the same wall ("the unifier would have to say
*why*"). Not recommended beyond what is built.

### (d) A budget relative to the first pass

It refuses right programs, and here is one kind: a proof that needs `lambdas_held`'s second pass. Two
accepted programs do (`lambda-held-for-a-later-lambda.sw`, `readsAtFraction`). Where that pass was measured,
on wrong proofs, a check with it costs 6.5 times the first pass alone with two laws and 8.5 times with three
[note, section 16: 1,469 and 4,292 against 226 and 502], so a right proof rescued by it can spend several
times its first pass before it is accepted [inferred]. Any multiple can be outrun by nesting deeper. Whether a proof is accepted would depend on a count of
steps. So a budget is right only for kind III, where it is built. The one other form that refuses nothing
is for the editor: show the first pass's error at once, marked as not final, and go on. It breaks SW-9354's
rule for a right program that needs a rescue, which would flash an error it doesn't have. Not recommended.

### (e) The memos kept, with all that the passes differ in compared (SW-9353)

Sound, and it is stage 1 below. But by 1.3 its floor is *P* times the right parts: 1.3 times is left to
gain at six steps, perhaps 7 times at three. Alone it leaves the 24.

### Side by side

| | Refuses an accepted program | Bounds what | Mechanisms at the end |
|---|---|---|---|
| (a) postpone | no, where a wait hides no failure a retry uses | kind I only; divides *P* | fewer: a site less each time |
| (b) parts of proofs | no (section 5.2) | right parts once; ways cost only what joins them | fewer: one store for five |
| (c) forced mismatch | no, if the argument is complete | programs, not proofs | more |
| (d) budget | **yes** | everything | one, but it can't be used |
| (e) memos across passes | no | the wrong part, not *P* | the same five, larger keys |

## 4. What other systems do

Read today in the sources named; what I couldn't check is said.

- **Lean 4** postpones. An elaborator that lacks something becomes a placeholder
  (`postponeElabTermCore`), and `synthesizeSyntheticMVars` loops "while progress is being made": resume the
  postponed, then default instances, then resume with errors reported, then *run tactics*, then report what
  is stuck. Resuming elaborates that sub-term again "from scratch", not the declaration. A `match` waits
  for its expected type and the types of what it matches (`waitExpectedTypeAndDiscrs`). A tactic block
  runs late, against its goal. An error becomes `sorry` and the rest goes on (`exceptionToSorry`), so a
  mistake costs one elaboration. Where Lean does try alternatives, it has our problem: overloaded names
  elaborate every candidate (`elabAppAux`, "overloaded, errors"), and default instances are "a backtracking
  search". [source:
  [SyntheticMVars.lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Elab/SyntheticMVars.lean),
  [Match.lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Elab/Match.lean),
  [App.lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Elab/App.lean). Not checked against
  the Lean 4 paper or the reference manual, which doesn't cover postponement.]
- **Agda** never guesses. A check that can't be made becomes a constraint, and the term a guarded constant
  that computes once it is solved (Norell's thesis, chapter 3; `postponeTypeCheckingProblem`). Solutions
  must be unique by default (`--require-unique-meta-solutions`); instance search "does not backtrack". What
  stays unsolved is shown yellow: the program is refused. One pass, and a program whose unknown has two
  solutions, as section 16's `SW-8740-misled` has, would be left yellow [inferred]. [source: [MetaVars.hs](https://github.com/agda/agda/blob/master/src/full/Agda/TypeChecking/MetaVars.hs),
  [the thesis](https://www.cse.chalmers.se/~ulfn/papers/thesis.pdf),
  [options](https://agda.readthedocs.io/en/latest/tools/command-line-options.html). "Never backtracks" is
  not a sentence of the thesis; it follows from the design.]
- **Rocq** infers an application's type and checks it against what is expected "after the fact", unless
  the function's `Arguments` say to propagate first (`&`): the choice between our P and N is the library
  author's, per function, not a retry. Unification delays what it can't do and tries heuristics in order
  (`ise_try`: patterns, first order, canonical projections, eta); type classes search like `eauto`.
  [source: [Arguments](https://rocq-prover.org/doc/V9.1.0/refman/language/extensions/arguments-command.html),
  [evarconv.ml](https://github.com/rocq-prover/rocq/blob/master/pretyping/evarconv.ml).]
- **GHC** generates constraints in one pass and then solves them; the solver "does not 'guess' types, or
  'search' among possible substitutions", since "backtracking seems unavoidable" otherwise.
  [source: [OutsideIn(X)](https://lirias.kuleuven.be/retrieve/237824), section 6. Quick Look not checked.]
- **Swift and Idris 2** try alternatives and stop at a limit: "unable to type-check this expression in
  reasonable time"; ambiguous names nested deeper than 3 are an error. [source:
  [TypeChecker.md](https://github.com/swiftlang/swift/blob/main/docs/TypeChecker.md),
  [Idris 2 updates](https://idris2.readthedocs.io/en/latest/updates/updates.html#ambiguous-name-resolution).]

What bears on us: nobody has cheap refusal *and* alternatives tried on failure. The two things worth taking
are Lean's: redo the smallest term, not the declaration; and a proof runs against a known goal, as a unit.

## 5. Recommendation: the parts of a proof are kept

### 5.1 The design

A **known part** is an expression in a proof that is checked against a proposition, where the goal and
every variable's type and value hold no unknown, and the expression doesn't call its own theorem.
Examples: the arm of a `match` in a proof; a tactic (`rewrite … then t`, `arithmetic […]`, `byComputing`)
given to a lemma once the lemma's type has been compared with its goal; the lines below a `let` in a proof.

For each known part the declaration keeps a verdict, for as long as the declaration is checked, across
every pass and way:

1. **Proved.** The part succeeded, solved nothing outside itself and left nothing waiting. It is admitted
   as a local lemma, by the means a failed body's finished local definitions are admitted today
   (`local.rs`, `preadmit`). Wherever the same source is asked the same question again, the lemma is the
   answer.
2. **Refused.** The part failed and left nothing but its error. Asked the same question under the same
   rules, it fails at once with that error. This is `known_arms.rs`'s rule as it is, kept across passes
   (SW-9353), with the whole-body rules in the key where the failed check used them.

The passes and ways stay, in today's order. They then re-do only what is not a known part: comparing a
call's type with its goal, solving its `_`s and implicit arguments, finding what a `match` is on.

### 5.2 Why nothing accepted is refused

- *Refused* is today's argument: the same code, question and rules give the same failure. Only a false
  "same" can hurt, and a shadow checks that (stage 1).
- *Proved* needs no comparison of rules at all. Suppose a later way would have failed that part, or proved
  it otherwise. The goal is the same proposition, the kept proof proves it, and nothing can tell two proofs
  apart (rules I and F). So with the kept proof the later way gets at least as far as without. A program
  accepted today is accepted by some way; on that way each known part either is met with a question not
  seen before, and is checked as today, or was proved before, and is proved.
- It can accept *more*: a proof whose parts are each rescued by a different way. That is a question below.
- It fails safe. A part with an unknown in its goal, or that left a note, a helper that refers to its owner
  or a waiting check, is no known part and is checked as today.

### 5.3 What it bounds

Refusing costs: each right known part once; the wrong part once for each set of rules it read; and the
joining code once a pass. Nesting no longer multiplies, since a part inside a part is met as a verdict.
What can still be dear is joining code that is most of the proof: a chain whose steps are checked before
their goals are known (section 16). Stage 0 counts how much that is.

### 5.4 The strongest objection, and the answer

*"This is a sixth memo. Every one so far needed lists of what to compare, each list was wrong once, and the
joining code can be the whole proof, so nothing is bounded by construction. Section 16 measured that no
answer could be used again."*

- The *proved* half compares nothing but the question. Its soundness is the kernel's rule, not a list kept
  in step with the elaborator. That is new: every memo so far keeps failures, because a success leaves
  things behind. A proof leaves nothing that can be told apart.
- It is the half that reaches *P*. Keeping failures can't (1.3), so going on as now ends at 24 whole checks
  however many more sections are written.
- Section 16's lambdas are tried *before* their goals are known. They are not known parts, and this does
  nothing for them; I claim no more. That case needs Matt's answer to section 16, or kind I work on
  `lambdas_held`.
- It isn't a sixth: at the end the arms, lambdas, receivers and given calls of a proof are one store with
  one key (5.5).
- And it is measured before it is built. If most of a failing proof is joining code, we stop at stage 0.

A second objection: *known parts must be recognised in the first pass, which right programs pay for.* A
goal's read-back can be hundreds of thousands of nodes (`known_arms.rs`, `MOST_HELD`). So the first pass may
only note a part (its place, its goal and scope as they are, the steps it took), and read nothing back
unless the body fails. Stage 2 stops if right programs take over 1% more steps.

### 5.5 Stages

Each is a lane or two of one to two hours, as the old note's sections were.

| Stage | What | Shows | Stop if | Agent time |
|---|---|---|---|---|
| 0 | Count, no change in behaviour: for a failing declaration, the steps of each pass; for each pass, the steps inside known parts that succeeded, inside the one that failed, and outside all (joining code). On `chain.sw` at 3, 6 and 8 steps, `later.sw`, `handler.sw`, section 33's `checkExact`, section 1's `searchDistinct`, *n laws* | the figure stages 1 and 2 should reach, before they are built | joining code is over half the steps on most of them | 1 lane, Sonnet, 1 to 1.5 h |
| 1 | Refused verdicts kept across passes (SW-9353), for known parts only; a shadow that checks each hit in full | within a pass, the factor of 7 at three steps | hits are under half of the failing part's checks | 1 to 2 lanes, Opus, 2 to 3 h |
| 2 | Proved verdicts: a known part that succeeded in a body that then failed is admitted and met again as a lemma. A shadow runs today's check beside it on the corpus and reports any program only one of them accepts | *P* times the joining code in place of *P* times the proof: `chain.sw` at six steps from 40 M to an estimated 5 to 12 M | right programs over 1% dearer; or the shadow finds a program refused | 2 lanes, Opus, 3 to 4 h, and a Fable review, 1 h: it makes terms |
| 3 | Delete what 1 and 2 replace (below); one store, one key | fewer lines, the same figures | | 1 lane, 1 to 2 h |
| K | Beside these, kind I, one site a lane, whole-body ones first: `local_retries` (no round unless a check read a helper not yet admitted; then admission when it is needed), then `rows_known`, `rows_joined`, `row_order` as constraints solved at the end | *P* halves where that site fired: `local_retries` fires 4 times of section 33's 18 | a wait hides a failure that a retry uses, and that retry can't go first | 1 to 2 lanes each; rows need a paper first |

### 5.6 What could be deleted

- After stage 1: `KnownArms::clear` at each attempt; the special cases that widen a hit by hand where the
  rule wasn't read (`FailedArm::same_searches`, `FailedArm::by_rules`), once the key says what was read.
- After stage 2, in proofs: `Fate`, which gives an arm's failure only in a way that is undone (a kept
  proof has no such limit); `kept_matches` for pattern `let`s; `failing_once` and `given_once` for calls
  and `rewrite`s in proofs; `arms_after_stop.rs`'s own steps for arms that are verdicts already.
- After each K: the site, its gate, and its line in `first_is_the_programs`. After `rows_known`: the
  `SettleOff` states that order it against `settle_body`.
- Not deleted by any of it: `cases_failed.rs` (a search, not a part), `unavoidable.rs` (programs),
  `lambdas_held`.

### 5.7 If calls are run by type (D4267, not answered)

Nothing above builds on it. If it is accepted, "plain or run" is a decision and not a try: `pure_first`,
`test_performs`, `not_plain_once`, `unavoidable.rs` and the marks of section 27 go, and so does one of the
four doublings in section 32's 24. The kept parts are untouched by it, since they are proofs.

## 6. A rule for new ways

Whatever is built, the count went from 10 to 43 in 24 days, and each addition multiplies. Proposed for
briefs and review:

- A new way says which kind it is (1.1). Kind I is built as a wait, or says why it can't be.
- A kind II way fires on its own evidence: a note left at the place where its rule was used, in the part
  that failed. Not on "the body failed" alone.
- It is scoped to the smallest node that holds both that place and the failure.
- Its lane reports the steps of a wrong program under it, beside the right one.

## Questions for Matt

- **May a proof be accepted that is refused today, because its parts were each proved in a different way?**
  Stage 2 can do that. It refuses nothing new. Recommendation: yes. If no, a proved part may only be used
  again where the rules in force are those it was proved under, which gives less (the chain's steps each
  use settling, so they would be proved again in every pass that turns it off).
- **Is section 6 a standing rule for new retries?** Recommendation: yes. Without it the figures above go
  back up as fast as they come down.
- **Start stage 0?** It changes no behaviour and says whether the rest is worth building. Recommendation:
  yes.

## Findings

- `retries.rs`'s "How many whole checks" says "at most six" and lists seven; section 27 repeats "six".
  Neither counts the passes inside each (15 to 24).
- `chain.sw` at three steps: `holes_by_arguments` fires 85 times and `propagate_failed` 65 in 15 passes,
  with no rescue [measured]. Section 12's leaving out doesn't reach a chain's steps.
- The old note's sections 2 to 6 describe a design that wasn't built; a line at its top saying so, and
  pointing at `retries.rs` for the list, would save the next reader an hour.

## 7. Stage 0 counted (SW-9369, 2 January 2027)

**The answer is stop.** On every program counted, the code that joins known parts is over half of the
steps (55% to 99.5%), and proved parts are 23% of them at most, mostly under 1%. Stage 2 would save from
nothing to 22%. Stage 1 would save 28% to 40% on the chains and nowhere half, counted with what each failed
check read (SW-9353, "Stage 1 with what a failure read" below): it isn't built either.

### What was counted

`STITCHWORT_RETRY_METRICS=1` also printed, for a declaration with a failed pass, how each pass's steps
divide (`crates/elab/src/known_parts.rs`, taken out again once SW-9353 had counted; it is in the history).
Taken as "outermost" parts the failed one is the whole body, 99.9% of every failed pass, and the stop rule
could never fire. So the steps are divided into: **proved** (in known parts that succeeded, at any depth),
**wrong** (in the innermost known parts that failed, without proved ones) and **joining** (the rest).

| Program | proved | wrong | joining |
|---|---:|---:|---:|
| `chain.sw`, 3 steps | 5% | 40% | 55% |
| 6 steps | 17% | 20% | 63% |
| 8 steps | 23% | 16% | 61% |
| `later.sw` | 0.0% | 35% | 65% |
| `handler.sw` | 0.2% | 33% | 67% |
| `others.sw` | 0.1% | 20% | 80% |
| `named.sw` | 0.0% | 42% | 58% |
| section 16, 1 law | 0.1% | 0.4% | 99.5% |
| `searchDistinct`, rebuilt | 2% | 10% | 88% |

### What the stages would leave

Steps in M, without those taken aside (so `chain.sw` at 3 steps is 27.7, not section 32's 28.9). A stage
leaves out what a part met before took; admitting and finding a kept part is counted as free. Stage 1 has
three figures: a failure holds only under **the same** retries of the whole body; where the rules that it
**read** are the same, which is the note's rule (SW-9353); or under **any**.

| Program | right | today | stage 1, same / read / any | stage 2 | both, same / any |
|---|---:|---:|---:|---:|---:|
| `chain.sw`, 3 steps | 0.27 | 27.7 | 27.7 / 16.5 / 0.8 | 26.3 | 26.3 / 0.7 |
| 6 steps | 1.15 | 38.4 | 38.4 / 26.0 / 0.9 | 31.8 | 31.8 / 0.8 |
| 8 steps | 1.92 | 58.2 | 58.2 / 41.6 / 1.2 | 45.1 | 45.1 / 1.0 |
| `later.sw` | 6.1 | 25.1 | 14.8 / 14.8 / 14.4 | 25.1 | 14.8 / 14.4 |
| `handler.sw` | 1.77 | 14.8 | 9.2 / 9.2 / 4.1 | 14.8 | 9.2 / 4.1 |
| `others.sw` | 1.78 | 14.9 | 9.1 / 9.1 / 4.2 | 14.9 | 9.1 / 4.2 |
| `named.sw` | 3.16 | 20.3 | 13.7 / 13.7 / 11.9 | 20.3 | 13.7 / 11.9 |
| section 16, 1 law | 10.7 | 66.3 | 66.2 / 64.2 / 63.0 | 66.2 | 66.2 / 63.0 |
| `searchDistinct`, rebuilt | 0.48 | 13.8 | 13.7 / not counted / 0.3 | 13.4 | 13.4 / 0.3 |
| `searchDistinct`, section 1's message | 0.48 | 22.5 | 22.5 / 22.5 / 0.4 | 22.2 | 22.2 / 0.4 |
| section 33, `checkExact` | 35.2 | 351.3 | not counted | | |

- The chain rows are shares of the counted run applied to today's steps (see below).
- `checkExact` was refused in 70 s; with the count on it didn't end in 150 s.
- `searchDistinct` is today's proof with section 1's `rewrite <- same then inRest` put in. It is refused
  with `E-REWRITE-NOTHING` in 15 M steps, not section 1's mismatch after 1,000 M: not that repro. SW-9353's
  copy has the same line in place of the proof's last step and is refused with section 1's message, in
  22.5 M; the 13.8 M wasn't met again.
- Section 16 with 2 and 3 laws (1,469 and 4,292 M there) wasn't run.
- `others.sw` and `named.sw` are extra, for the one not counted.

### Stage 1 with what a failure read (SW-9353, 2 January 2027)

**The answer is stop again.** Every rule in which two passes differ noted when it was read: settling,
variables first, propositions, which check of the two it is, whether a call that can't be judged was met,
the six things a last check does, `cases` followed, fields and early looks, helpers admitted and facts
built. A failure of an earlier pass then holds where none of those that it read has changed. That leaves out
40%, 32% and 28% of the chains' steps, and on no program half.

- **Only the chains and the one law gain from it.** What `later`, `handler`, `others` and `named` save, they
  save under the same rules already: failures met twice within one pass, which `known_arms.rs` doesn't keep
  today.
- **The rules are read, in the chains.** Each pass turns on a rule that the failing step uses. Settling,
  variables first, the check for what can't be judged and the last check's comparison each keep failures
  apart. If one of them had never been read, the 3-step chain would be left with 9.3, 10.7, 9.8 or 4.5 M of
  the counted 28.0, in that order: the last check's comparison, by the arguments as they are written, costs
  the most.
- **How much is caution?** A rule that is off is noted as read, since what it would have done isn't known.
  Counted instead where a rule made a difference in either of the two checks, and with the rules that
  differ within a pass left out, the chains would be left with 49%, 40% and 43%, `handler` and `others`
  with 29% and `searchDistinct` with 6%. That is known only after the second check, so it is no rule to
  build on, and it isn't a strict bound: in a second check, asking which check it is counts as a difference.
- **`searchDistinct` is lost for another reason.** It calls itself, and `known_arms.rs` keeps nothing in such a
  declaration (`modes` is `None`), in a pass or between two.
- **`Ctx::fn_depth` is compared and needn't be**, it seems: only a lint reads it, and a failure leaves no
  lint. With it compared, as today, the chains save 28%, 12% and 8%. The figures here leave it out.
- **What wasn't shown** is that no code reads one of these rules without noting it. Building the rule would
  need that, and the notes that an earlier pass leaves given again.

### Where the estimates were wrong

- **"3 to 8 times less" for the chains.** Both stages give 1.05 to 1.3 times where a failure holds only
  under the same retries, and 38 to 60 times under any. In a chain every pass runs under another set of
  retries, and within a pass today's memos leave nothing to repeat. So the gain is all in refusing a
  later pass without running it, which is what the retries are for.
- **"`chain.sw` at six steps from 40 M to 5 to 12 M" from stage 2.** 31.8 M.
- **"A factor of 7 within a pass" at three steps, stage 1.** In the chains no part is refused twice in one
  pass that isn't left out already. The `match` proofs do repeat within a pass: stage 1 saves 32% to 41% there
  under the same retries.
- **"Each right part once".** Right parts are a small share: nowhere do they come near the rest.
- **5.1's "an inner step's goal is free of unknowns when it is checked".** True in the `match` proofs
  (`later`, `handler`, `named`: every check of a proposition was a known part; `others`: 12 unknown goals and
  48 checks left waiting of 400). Not in the chains: at three steps 370 of 2,271 checks of a proposition had
  an unknown in the goal and 323 solved one from outside (31% together; 16% at eight steps). In
  `searchDistinct` 134 solved one from outside and 276 left a check waiting, of 3,816. No part was refused for
  an unknown in scope.
- **Stage 1's own stop rule** (hits under half of the failing part's checks) wasn't measured: the count is of
  steps.

### How the counting could mislead

- **It changes the chains it counts.** Reading a goal computes values, later checks then take fewer steps,
  and memos and limits go by steps. The counted runs took 0.9%, 53% and 52% more than today's at 3, 6 and 8
  steps: at 8, a try that runs out of its step limit today finishes. The other six programs took the same
  steps within 0.002%.
- **Only what goes through `check` is a part.** What is elaborated another way counts as joining code, which
  may overstate it; the one-law program has only 49 known parts in five passes.
- **"The same" is compared as written** (no call computed) and by the retries running, so it can miss a
  repeat. "Any" ignores all rules, so it overstates. "Read" counts a rule as read wherever it was asked and
  could have mattered, and two passes with helpers or built facts as having others: it can miss a repeat,
  and would overstate only if a rule were read somewhere without a note.
- A part is found again by its place and form in the source; a call of its own theorem goes by the name's
  last part.
