# Common errors and what they usually mean

Part of the [proving guide](../proving-guide.md), which has a line for each. `stitchwort explain CODE` says more about any code.

Each was run on the example named; the output is quoted, shortened.

## `E-CANNOT-INFER`

- **`E-CANNOT-INFER`**: a type isn't known yet where it's needed, usually a
  lambda's parameter or a record literal before what fixes it
  (15 items in agentic-proving.md §5 D). Annotate it.

  ```
  [E-CANNOT-INFER] Error: can't tell what `p` is, so can't look up `.name`
    Note: … annotate it, as in `(p: Person) => p.name`, or write the function's full name
  ```
  (`examples/reject/dot-cannot-infer.sw`.) `E-UNSOLVED` ("can't work out an
  implicit argument") is the same problem for an implicit: give it with
  `f [x := …]`. An implicit that a definition applied to it fixes, as
  `doc` in a lemma's `(head: Is doc shape)`, is worked out from an argument
  of type `Is (Nest 2 x) shape`, even though `Is` computes on `doc`, so
  lemmas can take such binders implicitly
  (`examples/accept/unknown-solved-from-whole-arguments.sw`). Only an
  unknown that is a whole argument of the call is solved so: one inside an
  argument (`Is (Nest ?n x) shape`) still needs the computation, or
  `[x := …]`, to fix it. An unknown predicate facing one given as
  `(place hang => …)` is solved with it only when a data unknown of the
  same call (a `doc`, not a function or a type) faces a known argument
  too, as in `HangLays kinds doc indent pre post`
  (`examples/accept/unknown-solved-beside-lambda-argument.sw`). A thunk
  given as `() => …` needs no such neighbour: `Parse.Follows same alike
  (() => bump()) (() => bump())` fixes `p` and `q` of a lemma taking them
  implicitly (`examples/accept/unknown-solved-facing-thunk.sw`). Its
  continuations `j` and `k` are fixed too once `p` and `q` are: what the
  first parser read, stuck inside the goal on a variable the goal binds,
  is abstracted from the rest of the goal's parser
  (`examples/accept/continuation-solved-by-abstracting.sw`). Where two
  docs compute alike (`[Doc.text t, ..rest]` and `rest` under
  `allKeysFrom`), a hypothesis read first can fix the wrong one: give it
  with `[docs := …]`.

## `E-REFL`

- **`E-REFL`**: the two sides don't compute to the same value. Usually the
  goal is stuck on a variable (needs a `match`, `cases`, or a lemma such as
  `Nat.addComm`), or the statement is false; check the counterexample note.

  ```
  [E-REFL] Error: `byComputing` can't prove this
    │ theorem plusComm (n: Nat) (m: Nat): n + m = m + n := byComputing
    │                                                       ╰─── `n + m` and `m + n` aren't equal
    │ Note: `byComputing` proves `a = b` only when both sides compute to the same value
  ```
  (`examples/reject/plus-comm-by-rfl.sw`.)

## `E-CASES`

- **`E-CASES`**: a case nothing closed. The notes give that case's
  hypotheses, its goal, and often a counterexample, which usually means the
  statement is false:

  ```
  [E-CASES] Error: `cases` couldn't close the case it reached by the splits a = True, (n <= 2) = False
    Note 1: h: n ≤ 3
    Note 2: goal: False = True
    Note 5: this statement is false; a counterexample: a = True, n = 3
  ```
  (`examples/reject/cases-open-case.sw`.) If it's true, give the case's
  proof with `cases then t`. The splits are in the order they were made, the
  nearest to the open case last. A value it split on is shown as the call it
  came from, as the statement or a definition it uses writes it, where one is
  found that is shorter (`(holdById id).first.means way theatre = None`, not
  the filter that computes to). A name with a `✝` can't be written in the
  proof (`now✝` is an earlier `now` than the one in scope), and `_` stands for
  a value nothing else in the message mentions.

## `E-CASES-BUDGET`

- **`E-CASES-BUDGET`**: more than 64 cases, or more than 20 million
  evaluation steps (a goal holding a large computation, such as a whole
  drawn map; state the fact about one row or cell instead and prove that).
  The note says what it split,
  and, when every variable is finite, points at `Finite.check`
  (`examples/reject/cases-budget.sw`). Otherwise prove a fact that decides
  several cases at once and pass it with `cases then t`, or `match` by hand.
  If `t` has a `cases` of its own (`cases then Sql.Steps.transaction cases`),
  try `t` without the `cases then`.
  A record type with many fields can exhaust the budget without an
  interesting case: `cases` falls back to splitting each field, and 11
  fields of a few values each multiply past 64 cases. Match on the
  constructor first (`match r with | Row a b … => cases`), then use `cases`
  on the one field that matters.
  The same error comes sooner when a case grows too large to split: a
  goal and hypotheses that, written out in full, have more than a million
  parts, where what is split is in the large part itself
  (`examples/reject/cases-split-too-large.sw`). A large part that it isn't in,
  such as the hash of a token, doesn't matter.

## `E-ARITHMETIC`

- **`E-ARITHMETIC`**: the facts don't give the goal. "an integer model …
  satisfies the facts" names values for the atoms; often a fact is missing
  (pass it in `arithmetic […]`) or an atom hides arithmetic (`x % 2`, `x / 2`,
  a call). With a counterexample note, the statement is false
  (`examples/reject/omega-integer-model.sw`). Very large coefficients fail
  differently: near 2^160 they are "too large" for the search, and a chain
  near 2^106 runs it out of budget, so keep coefficients under about 2^110.
  State small lemmas that eliminate one variable per call instead of one
  `arithmetic` over the whole chain.

## `E-MATCH-MOTIVE`

- **`E-MATCH-MOTIVE`**: generalising a `match`'s scrutinee makes the type
  ill-formed, because something else in the type depends on it. The note
  says the fix: a top-level helper with a written signature
  (`examples/reject/match-bad-motive.sw`).

## Rewriting and matching

- **`E-REWRITE-*`**:
  - `E-REWRITE-NOTHING`: the left side isn't in the goal as written, nor as it computes. The
    notes show the goal "as written" and "as it computes", and say when the
    goal already holds by computing (`examples/reject/rewrite-nothing.sw`).
    When the note says the goal already computed past the rule, a side with
    no variables has folded to a literal: close that step with `byComputing`,
    or use `J` with an explicit motive. The elaborator also folds closed
    constants in a type annotation (`Float.Model.pow2 1074` becomes its
    value), so a rule about `pow2 1074` can silently find nothing there;
    `J` with the motive written out works.
    A `match c: e` refines the hypotheses that mention `e` as well as the
    goal, so inside its arm a hypothesis already has the branch's form: use
    it as it is rather than rewriting it
    (`examples/reject/rewrite-refined-by-match.sw`). A proof follows a
    program's `if` by matching on its `Bool` (its condition), or on the
    comparison's decision when the arms need its proofs; also for `if a && b`: one
    `match e: a && b with` refines the goal, and `arithmetic` reads `e` as
    `a ∧ b` or `¬(a ∧ b)` (`examples/accept/match-if-and.sw`). Usually the goal
    unfolded the definition first: rewrite with a lemma about the unfolded
    form, or state the step with `calc`.
  - `E-REWRITE-NO-RULES`: a definition listed by name gives no rules because
    every arm is an unguarded constructor pattern, so its calls already
    compute (a guarded arm is a rule, its guard a premise found as for
    `rewrite f.eqK`: `examples/accept/rewrite-repeatedly-guarded.sw`). Close
    with `byComputing`, or list one of its arm equations instead
    (`rewrite f.eq1`). When other listed names do give rules, it is
    `W-REWRITE-NO-RULES` at that name and the call continues without it
    (`examples/reject/rewrite-repeatedly-no-rules.sw`,
    `examples/accept/rewrite-repeatedly-no-rules-warning.sw`).
  - `W-MATCH-NOT-FOUND`: a `match h: e` whose `e` is in neither the goal nor
    a hypothesis (as they compute) refines nothing, so each arm has the goal
    unchanged. It is given when the arms don't use `h`, and also when they
    fail to check, so that the arms' errors (an unsolved `?42`, an unfolded
    parser run) are read beside the cause. The note shows the goal as the
    search saw it; write `e` as that shows it. Inside a definition the
    goal mentions, only the same term is found, while `rewrite` finds one
    that is equal up to computation (another function with the same arms).
    (A function argument written
    `f x` where the goal has `y => f x y` is found as written, unless the
    occurrence is only inside a call.) Day 12's `% 90` against the program's
    `% 45` is this (`examples/reject/match-not-found-arm-fails.sw`).
    An unnamed `match` is given it too, but only when its arms fail: it
    is often a case split for the arms' own sake (SW-1721,
    `examples/reject/match-not-found-unnamed.sw`).
    **Decisions that depend on each other are nested, not matched
    together.** `match e1, e2 with` looks for both expressions before
    deciding either. A program that tests `e2` only after `e1` came out one
    way (`let Some x := e1 else …` and then `let Some y := e2 else …`, or a
    `match` inside an arm) has `e2` inside an arm of its first decision,
    which the search never reads: a hypothesis about the program shows `e2`
    only once `e1` is decided. So the one `match` refines for `e1` alone,
    the impossible cases aren't dropped (`E-NONEXHAUSTIVE` for `Some _,
    None`), and the warning names `e2` and says to nest: `match e1 with |
    Some x => match e2 with | Some y => …`, one `match` for each decision,
    in the program's order; or `cases`, which takes the decisions in that
    order itself. The `E-NONEXHAUSTIVE` beside the warning marks the
    expression not found and says the case it lists may be impossible; it
    offers no arm to add (SW-7839). (SW-7751,
    `examples/reject/match-two-decisions-at-once.sw`; `quoteNeverOver` in
    `docs/guide/examples/quotes.sw`). Expressions the hypotheses show side
    by side (`f a = Some 1 ∧ g b = Some 2`) can share a `match`.
  - `E-REWRITE-MOTIVE`: replacing the term makes the goal ill-typed, usually
    because an `auto` proof (the `i < xs.length` in `xs.getLt i`) is about
    it. Rewrite a larger term (`xs.getLt i`), or use `calc`
    (`examples/reject/rewrite-motive-auto.sw`).
  - `E-REWRITE-PREMISE`: the rule matched but its premise (`x ≤ n`) isn't a
    hypothesis, and neither `arithmetic` nor computing it proves it; give it in the rule
    (`examples/reject/rewrite-premise-unproved.sw`).
  - `E-REWRITE-NO-GOAL`: no expected type; ascribe it, `(rewrite p then t: a = b)`,
    or use `rewrite p at h`. A `rewrite p` on a line of its own above a block's
    result is a statement with no goal; write `rewrite p then result`
    (`examples/reject/rewrite-no-goal-statement.sw`).
  - `E-REWRITE-BUDGET`: the comparisons were too expensive. That says
    nothing about whether the occurrence is there; use a more specific rule
    or `calc`.
  - `W-REWRITE-UNCONFIRMED`, `W-MATCH-UNCONFIRMED`: the search over what
    the goal computes to ran out (the goal is too large unfolded, or the
    budget went), where the `rewrite` or `match` used to fail with
    `E-RESOURCE` or `E-REWRITE-BUDGET`, so the term was replaced only where
    the goal and hypotheses show it, without checking for copies inside
    calls. The proof is still checked in full: a copy left inside a call
    makes a later step fail (the body, an arm) with its own error, never
    makes a wrong proof check (`examples/accept/as-written-unconfirmed.sw`,
    `examples/reject/as-written-unconfirmed-copy.sw`). Neither is given
    where copies can be ruled out, as beside a large `digest token` for a
    `match` that isn't only about `token`
    (`examples/accept/match-beside-too-large.sw`). To get the full
    search back, make the large argument a variable. A near miss the goal
    repeats (the same call, computed, wherever a definition's body is
    copied) is compared once, so it doesn't use up the budget
    (`examples/goals/rewrite-repeated-near-miss.sw`); and where the goal is
    too large, a near miss shown beside the occurrence (`at 3001 * at 2999`
    for `at 3000 * at 3000`) gets a bounded share of the budget, past which
    it is left like a copy inside a call
    (`examples/accept/rewrite-near-miss-bounded.sw`).

## What `auto` can't decide

- **`E-AUTO-NONE`, `E-AUTO-FALSE`, `E-AUTO-STUCK`**: no decision procedure
  (or one not yet checked, `examples/reject/auto-waiting.sw`), or, for a type
  of data, no variable in scope that has it
  (`examples/reject/auto-value-not-in-scope.sw`); the
  proposition is false (`examples/reject/auto-membership-absent.sw`); it's
  stuck on a value not known here:

  ```
  [E-AUTO-STUCK] Error: can't decide `(b || not b) = True` here
    ╰── it involves values that aren't known here, and computing it doesn't settle it
    Note: establish it first, with `if h: … then … else …` or `match h: … with`
  ```

## `E-TERMINATION`

- **`E-TERMINATION`**: a recursive call isn't on a piece of an argument.
  Add `decreasing e`, or recurse on the pattern's own variable:

  ```
  [E-TERMINATION] Error: can't show that `half` terminates
    ╰── this recursive call might not terminate: the 1st argument, `predecessor n`, isn't seen as smaller
  ```
  (`examples/reject/non-structural.sw`.) When the recursion follows a value
  that isn't a part of an argument (halving a number, walking a graph),
  choose in this order ([fuel.md](../proposals/fuel.md) §4, the guide's
  "Fuel, and when to use it"):
  1. `decreasing` when the measure is in the code's own values (no fuel,
     no out-of-fuel arm, an `unfold` equation for proofs);
  2. fuel computed from a real bound of the input (the number of states,
     cells or characters left), with a theorem that it is enough, or that
     running out means something ("it loops");
  3. fuel with an explicit give-up (`Option`, `Fail`, an `OutOfFuel`
     outcome), only after trying to prove termination; theorems that
     depend on the cap say so; never a value of the answer's own type;
  4. `{Partial}`, only for a process meant to go on indefinitely or whose
     termination can't be proved;
  5. never an arbitrary constant with a silent fallback.

  In a theorem, the whole theorem can't be given to a lemma, as in `lemma (x
  => same x) k` inside the proof of `same`: the lemma could use it at the
  value being proved. Give the lemma the fact at one smaller value (`same
  k`), or let it take the fact for smaller values only, with `decreasing` on
  the theorem (`examples/accept/theorem-given-to-lemma.sw`).

  **`E-DECREASING`** is the same with
  `decreasing`: the message shows the goal (`n - step < n`) and what's in
  scope; give `[decreasing := …]` or guard with `if … then`
  (`examples/reject/decreasing-missing-proof.sw`). A later call's decrease
  can't come from an earlier recursive call's result: the checker knows the
  arguments' parts, not facts about the function's own result. Take the
  result apart and guard the next call (`| Succ k => if h: k < n then f k
  else …`), or carry the bound in an argument (SW-976 item 6, AoC 2021 day
  16's decoder; it used the run-time guard).

  ```stitchwort
  def throughResult (n: Nat): Nat
      decreasing n
  :=
    if one: 1 < n then
      match throughResult (n - 1) with
        | Zero => 0
        | Succ k => if h: k < n then throughResult k else 0
    else 0
  ```

## `E-RESOURCE`

- **`E-RESOURCE`** ("ran out of resources"): not a type error and not a
  failed test; the checker gave up within its limits. In proofs it usually
  means a definition is being computed in full, on a big literal or on
  unknown arguments. Run on a scratch file
  (`theorem evenBig: isEven 3000000 = True := byComputing`, with `isEven (Succ
  n) = flip (isEven n)`, so each call waits for the one inside it):

  ```
  [E-RESOURCE] Error: ran out of resources: it recursed more deeply than allowed
    │ theorem evenBig: isEven 3000000 = True := byComputing
    │                    ╰──────────────────── while checking this
    │ Note 1: this isn't a type error or a failed test: there's no answer within the limits
    │ Note 2: it happened while checking `evenBig`
    │ Note 3: it ran out while unfolding `flip`
  ```
  The last note names the definition being unfolded (for "a value was too
  large to write out" too, unless it is the standard library's); when it
  doesn't, find it by replacing parts with `?`. Then see [performance.md](performance.md). Other forms:
  "a value was too large to show" (aoc/NOTES-2024.md:1479–1485). A `match`
  that runs out on a call given a number also says so: "`outer` is called
  here with the number `12`, so it is computed in full: make the number a
  variable, stating a lemma for any `n`, and use the lemma with `12`"
  (a capped check now falls back to `W-MATCH-UNCONFIRMED` instead:
  `examples/accept/as-written-unconfirmed-slow-check.sw`).

  `E-RESOURCE` points at the declaration, not the pass that gave up. To see
  where it happened, run the check with `STITCHWORT_TRACE_RESOURCE=1` on a
  release build made with line tables
  (`CARGO_PROFILE_RELEASE_DEBUG=line-tables-only`): it prints the kind of
  limit and a backtrace on stderr with file and line numbers
  (`RUST_BACKTRACE` isn't needed; docs/testing.md).

  A declaration is often checked in several ways. Where one found an error
  and another ran out, the error is reported, with a note that another way ran
  out: look at the error first, but the proof may be right and only too
  expensive to check.

  A check can take minutes before it runs out (its limit is 10 billion
  evaluation steps, and some of the ways of checking a declaration that are
  tried after one failed have a limit of their own). While it runs, `stitchwort check` says which
  declaration it is on and what it is unfolding, after 250 million steps
  (about 7 s) and each time the steps double. If it is trying a declaration
  again after an error, it says where that error is a few seconds after
  meeting it, and prints the error itself once every way has failed. A note on
  the steps:

  ```
  note: still checking `Main.t`: over 250,000,000 evaluation steps so far, unfolding `countdown` (each way of checking it stops at 10,000,000,000, so the total may be more)
  ```

  Two of the roguelike's
  three failures in one proof were this (games/rogue/PROOFS.md:216–226).
  A `rewrite` or `match` whose goal (or a hypothesis) is too large once its
  calls are computed, on a call with a large literal such as
  `settle plan 1000`, no longer fails this way when the term is shown in the
  goal: it is rewritten or refined where it is shown, with
  `W-REWRITE-UNCONFIRMED` or `W-MATCH-UNCONFIRMED` (above). Where it
  isn't shown, it is still `E-RESOURCE`: state the lemma for any `limit`
  and instantiate it (AoC 2020 day 11's `settledExactly`).
  A hypothesis that is only carried along no longer runs out either: a
  `rewrite` at another hypothesis, a tuple `let` on a lemma's proof, or a
  `match` on an expression reads every hypothesis back, and one whose calls
  compute to something too large to write out (`big: q (grow 30 (Leaf x))`)
  is read with its calls as written instead, and an open goal shows it that
  way (`examples/accept/large-hypothesis-carried.sw`, SW-4091). A
  `match` that can't see an occurrence of what it matches on inside such a
  call leaves that hypothesis unrefined, and one that refines such a
  hypothesis where it shows the term warns `W-MATCH-UNCONFIRMED`
  (`examples/accept/large-hypothesis-match.sw`). What still runs out is a step whose
  own target is that large, such as `rewrite same at big` itself: the error
  points at the step. Then prove the step once with the large part as a
  function's argument and apply it, so that the value is never written
  out: with `transport (p: Nat → Prop) (x z: Nat) (e: x = z) (h: p x): p z
  := rewrite e at h then h`, the step is
  `transport (n => q (grow 30 (Leaf n))) x z same big`.

## `E-TYPE-MISMATCH`

- **`E-TYPE-MISMATCH` with a computed type**: the expected type is shown as
  it computes, which can look unlike what you wrote: `lcg seed < 2147483648`
  is expected as `… % 2147483648 ≤ 2147483647`, and `Nat.modLt _ _` with
  holes then doesn't match. Give the lemma its arguments
  (`Nat.modLt (seed * 1103515245 + 12345) 2147483648` checks).

## `expected Float.isValid`

- **`expected Float.isValid N`**: a local equation about a float constant
  in scope (`pv: Float.Model.pow2 1074 = …`, or one about `units` of a
  literal) can make the checker fill a
  float literal's validity proof with `pv`, giving `expected Float.isValid N`.
  Inline the step with `byComputing` instead of keeping the local equation
  (bug SW-3887).

## A message that misled you

When a message hid the real problem (22 items in agentic-proving.md §5 C), say so in the
report: messages get fixed from those reports.
