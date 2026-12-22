# Proposal: the kernel keeps calls it doesn't need to compute

SW-7444, 22 Dec 2026. A design note: no code. For the lanes that would
implement it and for whoever reviews their soundness.

## 1. Summary

**The problem.** After today's elaborator fixes (SW-7434, SW-7437, SW-7436,
SW-7439, SW-7440), a definition whose result type mentions a huge number
nobody needs, `Big (tower 6 3 % 7)`, elaborates in under a millisecond, and
then the kernel spends 51 s on it: it multiplies the number out 11 times
(measured, section 2). None of the 11 decides anything. Each comes from
one of three places where the kernel turns a call into its result before
anything has asked for the result:

1. a case's goal is read back with calls that step at once forced
   (`quote_folded`);
2. an equation written without its type, `Eq(None, a, b)`, gets the type
   filled in fully computed (`quote`);
3. a closed theorem whose proof is `Refl` alone has its statement evaluated
   strictly.

Conversion is not at fault. `CallMemo` and the arguments-first comparison
work as designed; they miss because by the time `conv` runs, one side is
already a number and the other still a call, and a call against a number can
only be settled by computing (section 3).

**The change.** Three stages, one kernel change each at most:

| Stage | Where | Change | Kernel? |
|---|---|---|---|
| 1 | `check_case`, `check_num_case`, `sort_of` | read the goal back as written (`quote_as_written`), as substitution has since SW-7434 | yes, one line in `quote_kept` |
| 2 | `admit_group` | the caller may ask for a `Refl` body to be checked on the glued route; the elaborator asks for its generated equations | yes, one flag |
| 3 | elaborator: generated equations and unfolding lemmas | state the equation's type, as written, instead of `Eq(None, …)` | no |

**What it should do.** On the probe (`docs/reviews/repros/SW-7444-goal.sw`,
`tower 6 3`): kernel time 51 s to about nothing, 11 computations to 0
(estimated from the measured breakdown: each stage removes sites whose cost
was measured, but no stage was built, since this is a paper lane). Every
change replaces a term or a route by one the spec already says is
equivalent, so only running out of resources can refuse what the kernel
accepts today; for stage 1 that needed a fallback (section 4). The kernel
runs `matches_at_once` only in that fallback.

What stays: a proof that really compares `tower 6 3 % 7` with `5` computes
it. That is the answer depending on the computation.

## 2. What the kernel computes today (measured)

Probe: `docs/reviews/repros/SW-7444-goal.sw`. It is the `FAMILY_GOAL`
source of `crates/cli/tests/tools/dead_branch_big_number.rs` with a `C` arm
that checks (the test's `C` arm is an error on purpose, to keep the
definition from the kernel, as its doc says), and `tower 6 3`.

```
def pick (m: Nat) (v: V Nat m): Big ((tower 6 3) % 7) := match v with
  | N => base ((tower 6 3) % 7)
  | C x xs => base ((tower 6 3) % 7)
```

Main's release binary (built 13:02 on 22 Dec, `bd9a474e53`, with the dev
features, so with `validate_marks`), `STITCHWORT_JOBS=1 check --no-cache
--timings=all`:

| Declaration | elab ms | kernel ms | steps |
|---|---|---|---|
| `Probe.pick` | 0.4 | 13,998.5 | 2,142 |
| `Probe.pick (equations)` | 111.8 | 37,044.3 | 3,072 |

The step counts are tiny because a multiplication of two huge numbers is
one step. So the step budget doesn't see this cost at all (finding F2).

The same run under `/usr/bin/sample` (2 ms interval, whole run; 17,628
samples in the checking thread, about 2.7 ms each against the kernel
times). Every heavy stack ends in `native::run_numbers` and `num_bigint`'s
multiplication. One computation of the number is about 1,690 samples
(4.6 s). The stacks, by what called the computation:

| | Site | Samples | Computations | Declaration |
|---|---|---|---|---|
| A | `check_case` → `Ctx::quote_kept` → `quote_folded` → `force_now` | 686 + the first 3 s, before sampling began | 1 | `pick` |
| B | arm body: `check_app` → `found_as_expected` → `conv` → `conv_step` → `native::compare_lazily` → `force_now` | 3,419 | 2 (one an arm) | `pick` |
| C | `declare_def` → `check_type` → `infer_eq` → `quote` → `force_now` | 1,695 + 1,676 | 2 (one an equation) | equations |
| D | `define_group` → `admit_group` → `unless_out_of_frames` → `eval` (the unglued route for a `Refl` body) | 3,362 | 2 (both in the closed equation `pick 0 N = …`) | equations |
| E | `define_group` → `install_group` → `reference::validate_marks` → `check_type` → `infer_eq_typed` → `check_app` → `found_as_expected` → `conv` → `compare_lazily` → `force_now` | 1,699 + 1,686 + 1,688 + 1,677 | 4 (each side of each equation) | equations |

Total 11: 3 in `pick` (3 × 4.6 = 13.8 s against 14.0 s measured) and 8 in
its equations (36.8 s against 37.0 s).

Smaller probes with `tower 5 5`, where one computation is about 160 ms
(`theorem calib: ((tower 5 5 % 7) == 9) = False := byComputing`, kernel
158 ms, the least of three runs). The machine's load was 30 to 57 from other
lanes during these, so they are a rough cross-check of the counts, not
timings to quote; least of three runs:

| Probe | Kernel ms | In units | Predicted from the table |
|---|---|---|---|
| `pick`, as above | 577; equations 1,118 | 3.7; 7.1 | 3; 8 |
| `g (b: Bool): Big (…)`, two arms, both equations closed | 388; equations 1,516 | 2.5; 9.6 | 3; 10 (C 2, D 4, E 4) |
| `h (n: Nat): Big (…)`, arms `0` and `Succ j`, one equation closed | 514; equations 1,232 | 3.3; 7.8 | 3; 8 |
| `opaque def q (n: Nat): Big (…) := base (…)` | 457 | 2.9 | 3 (C 1 and E 2, for `q.unfold`) |
| `def big: Big (…) := base (…)` (no case, no equations) | 0.1 | 0 | 0 |

So the brief's list maps onto the table like this: "`check_case` reading the
goal back" is A; "conversion in `check_app`" is B (and E's inner frames);
"`infer_eq_typed`" is E, which is the dev-only validator, not the kernel
proper (below); "`infer_eq` when declaring equations" is C; "`opaque_unfold`
declaring an unfolding lemma" is C again, through the same `Eq(None, …)`
(`crates/elab/src/opaque.rs` 337-341). D was not on the list.

`validate_marks` (E) runs only in builds with the `reference` feature
(`check.rs` 3452-3457; `Taskfile.yml`, `DEV_FEATURES`: "The default
(distributed) binary has none"). Every binary a lane or Matt runs from the
repo has it, so its 4 computations are real time here, but it is a
re-check outside the trusted kernel. A distributed binary would compute 7
times.

The context probe (`docs/reviews/repros/SW-7440-context.sw` on
`lane/SW-7440`) is no longer a kernel matter: SW-7440's ticket records its
kernel time going from 16.6 s to 1.2 ms once the elaborator stopped
putting the computed number in the terms. I didn't re-measure it.

## 3. Why each site computes, and whether an answer depends on it

### A. The case's goal (`check.rs` 1898, 2245; `quote_kept`, 275)

`check_case` and `check_num_case` read the goal back once, `goal_term`, and
evaluate that term again in each branch's refined environment
(`refine_branch`, `check.rs` 2088; `check_num_case`, 2253).
`quote_kept` is `quote_folded` (`check.rs` 275-277), which keeps a glued
call as the call unless it steps at once (`value.rs` 6505-6512,
`matches_at_once`, 1494), and then forces it. `Nat.mod (tower 6 3) 7` steps
at once: a native's call does when the calls its numbers come to do
(`value.rs` 1483-1487), and `tower 6 3` matches on the number `6`. So the
goal `Big (tower 6 3 % 7)` becomes the term `Big 5`.

Does an answer depend on it? No. The term is "used up here": evaluated
again and never put in a checked term (`check.rs` 3234-3260, "Read-backs
that keep calls"). `docs/core.md` line 294 already says of all such
read-backs: "the result is convertible with the unfolded read-back's, since
a call means its unfolding". Forcing the call that steps at once was the
folded read-back's display rule (docs/proposals/folded-calls.md, stage 3:
`List.length (Cons x xs)` shows as `Succ (List.length xs)`); the kernel
shows nothing.

It also causes B.

### B. Each arm against the goal (`check_app`, `found_as_expected`, `check.rs` 888-894)

The arm `base (tower 6 3 % 7)` has the type `Big c`, with `c` a glued call
(the kernel checks a body with gluing on, `check.rs` 3528-3547). The goal,
after A, is `Big 5`. `conv` reaches a call against a number: `conv_step`
sends anything number-like to `native::compare_lazily` (`value.rs`
7221-7247), which unfolds a call when the other side "is a number"
(`native.rs` 726-744, the `force` at 740 and 743). Each arm's call is its
own value, so each arm computes it again.

Does an answer depend on it? Here, yes, and conversion is right: whether
`tower 6 3 % 7` equals `5` can only be found by computing. **This is why
`CallMemo` misses.** It is keyed on a pair of calls of one definition
(`value.rs` 6970-6977, `conv_step` 7161-7173); there is no pair, because A
already replaced one of the calls by its result. With the goal kept as
written, B compares `Nat.mod (tower 6 3) 7` with `Nat.mod (tower 6 3) 7`:
two calls of one native, compared by their arguments first (`docs/core.md`
line 294: "Conversion compares two calls of one native by their arguments
first"), then `tower 6 3` against `tower 6 3` the same way, then `6`, `3`
and `7`. Equal, nothing computed. So B needs no change of its own, and
conversion needs none at all.

### C. `Eq(None, a, b)`: the type filled in (`infer_eq`, `check.rs` 707-721)

The elaborator states a generated equation as `Eq(None, lhs, rhs)` under
its binders (`crates/elab/src/equations.rs` 3613; `opaque.rs` 337-341 for
`f.unfold`). The kernel infers `a`'s type, checks `b` against it, and
writes the type into the checked term with `cx.quote(&ty)` (`check.rs`
716): `quote`, the normal form. For `pick 0 N = base (…)` that type is
`Big (tower 6 3 % 7)`, and its normal form is `Big 5`.

Does an answer depend on it? No: `Eq(None, a, b)` is accepted or refused by
inferring one side and checking the other (`docs/core.md` line 81), before
the read-back. But the term does depend on it: this is the one read-back
that goes into a checked term, and D1293 keeps it unfolded on purpose, "so
checked terms and their hashes don't change" (`check.rs` 3255-3257;
`docs/core.md` line 294: "One that goes into a checked term still writes
the unfolding"). It also causes E.

### D. A closed `Refl` (`admit_group`, `check.rs` 3528-3547)

A body that is `Refl` alone has its type evaluated with gluing off, so both
sides are computed strictly; any other body is checked glued. The comment
gives the reason: `Refl` "forces both sides of the equation whatever the
mode", and strict is about 1.5 times faster than forcing glued calls
(SW-3930). `docs/core.md` line 295 has the rule and the fallback when the
strict route runs out of frames (SW-4896).

`pick 0 N = base (tower 6 3 % 7)` has no binders, so its proof is `Refl`
alone, and the strict evaluation computes the number in both sides: 2
computations. The other equation, under three binders, is a lambda around
`Refl` and takes the glued route: 0 here.

Does an answer depend on it? No. The premise is false for this statement:
glued, `conv` unfolds `pick 0 N` one step to `base (tower 6 3 % 7)` and
then has two calls of `base` with arguments equal call by call. A generated
equation is always of this kind: its right side is what the left side's
case tree steps to. The premise is true for what the rule was written for,
a closed statement proved by computing (`byComputing`, a `test`).

Both routes give the same verdict, by the spec's own words (line 295):
"Either route accepts only what conversion of the one checked type
accepts".

### E. The marks validator (`reference.rs` 2452-2470)

It checks the installed type again with `check_type`, glued. The installed
type is `Eq(Some(Big 5), a, b)` after C, so `infer_eq_typed` (`check.rs`
695-705) checks each side against `Big 5`: B's call against a number, four
times. It follows C: with a type as written in the term, both sides are
calls against the same call.

### Not measured here

- `unify_index`'s occurs check reads a value back with `quote` to find its
  variables (`unify_index.rs` 356-359), and looks at the types of those
  variables. A huge closed call in a type it walks would be computed. D1293
  excludes it from the kept read-backs for a reason (`konst x y` mentions
  `y` where its unfolding doesn't, `check.rs` 3257-3258). No probe here
  reaches it; I'd leave it until one does.
- The `d²/2` shape from SW-7434's review, section 5: a call kept at each of
  `d` nested matches is unfolded afresh at each level that forces it (+5%
  steps at depth 80). Stage 1 extends that to goals.

## 4. The changes

### Stage 1: goals read back as written (kernel)

`Ctx::quote_kept` calls `quote_as_written` instead of `quote_folded`. Its
three callers are `sort_of` (`check.rs` 1361), `check_case` (1898) and
`check_num_case` (2245). After it the kernel has two read-backs: `quote`
for a term that goes into a checked term, `quote_as_written` for a term it
evaluates or checks again (substitution since SW-7434, a cast's ends at
1556, and now these). `quote_folded`, and with it `matches_at_once`, is
called from `check.rs` only where a value as written is too large or
too costly ("Never narrows", below).

- **Removes** A and B: 3 of `pick`'s 3 computations; `pick`'s 14.0 s kernel
  time to about nothing (estimated: A's and B's costs are measured, the
  result isn't, since nothing was built).
- **Kernel complexity:** one line. The folded read-back and
  `matches_at_once` (with its work list, about 100 lines of `value.rs` from
  line 1494) stay on a kernel path, but only as the fallback on size and
  cost.
- **Spec text:** `docs/core.md` line 294, the sentence beginning "The
  kernel's read-backs that are only evaluated again or checked": all of
  them keep every call; drop the clause that sets substitution apart. The
  comment block at `check.rs` 3234-3260 the same.
- **How a reviewer checks it.** SW-7434's argument, which its Fable review
  accepted for substitution (`docs/reviews/SW-7434-review.md`, section 1),
  carries over word for word: the only difference is which term denoting
  the goal is evaluated in the branch; `f args` evaluates, glued, to the
  call, which means its unfolding; everything that takes a value apart
  forces first. The consumers to read are fewer than SW-7434's, because the
  goal only rides along through index unification (`scope.extra`,
  `check.rs` 2107-2120, substituted at 2139, never compared) and is then
  the expected type of the arm, which `check_form` forces before matching
  on it (`check.rs` 902). For `sort_of`, the term is checked by
  `check_type`, which should infer a call's type from its head without computing
  it (for the lane to confirm). Then: the whole soundness set
  (`examples::soundness_examples_fail_for_the_expected_reason`), and
  negative probes through a goal that holds a call that steps at once (a
  wrong arm, a missing possible arm, a false `byComputing`), same refusals
  on both binaries, as SW-7434's and SW-7437's reviews did.
- **Never narrows (D3688)?** Not by itself: this note first said it never
  does, and the review of SW-7450 (F1) found a program it refuses. A goal as
  written is convertible with the goal as forced, so no comparison changes
  its answer, but resources can: a call that steps at once is now written
  with its arguments, and one its unfolding drops can be too large to write
  out (`ignore True t`, `t` a tree of 2^40 nodes sharing its parts:
  `E-RESOURCE`). Or it can be small and take any number of steps to write,
  since writing a lambda out evaluates its body (`ignore True (u => f30
  Leaf)`, each `f` applying the one before twice; the second review's N1).
  And folded can be the costlier without bound too (a huge number beside
  such a lambda; the third review's T1). So in `quote_kept` the two take
  turns, each with 20,000 steps and big-number work to match, then four
  times as much, until one is done (`quote_as_written_or`, SW-7455,
  SW-7450), and `quote_folded` and `matches_at_once` stay on that path of
  the kernel. That costs under eight times the cheaper of the two. A
  definition could still be refused if it is within that factor of the 10
  billion steps: at the worst, once its read-backs, each done the cheaper
  way, come to over about an eighth of them, some half a minute in one
  declaration, whether in one value or many. The
  `d²/2` shape above also costs more (kernel time for a 40-deep match 5.5 ms
  to 42 ms, SW-7450's review, F2), so a definition already within a factor
  of about `d/2` of the step limit could still be refused; none is known.
  Checked terms and hashes don't move, since the kernel
  writes into terms only with `quote` (to confirm with the hash snapshots,
  all three: prelude, examples, projects).
- **Visible:** a kernel error that shows a goal shows it as written. The
  elaborator's errors come first in practice.

Opus implements (kernel), Fable reviews. Expected 20 min plus the review.

### Stage 2: the caller chooses the glued route for a `Refl` (kernel interface)

`admit_group` decides the route by `matches!(body.strip_loc(), Term::Refl)`
(`check.rs` 3528). Add a way for the caller to say "glued" for a member (a
flag on the member passed to `define_group`, or on the declared
definition; the lane picks), and have `declare_equation`
(`equations.rs` 3884-3914) say it for every generated equation. Default:
today's rule, so `byComputing` theorems and tests keep the strict route
that is faster for them.

- **Removes** D: 2 computations per closed equation (9.2 s of the probe's
  37 s). It must land before stage 3 or with it: once a closed equation's
  type is written out as `Big (tower 6 3 % 7)`, the strict route would
  compute that as well (3 instead of 2).
- **Kernel complexity:** one boolean read where `refl` is computed. No new
  checking code: the glued route is the one every non-`Refl` body takes.
- **Spec text:** `docs/core.md` line 294 ("except a body that is `Refl`
  alone, whose type is evaluated unglued") and line 295 ("One exception"):
  add "unless the caller asks for the glued route".
- **How a reviewer checks it.** The flag selects between two routes the
  spec already says accept the same statements (line 295), so an untrusted
  caller choosing wrongly can cost time or run out of a resource, never
  change a verdict. The reviewer confirms the flag reaches nothing else,
  and that the strict route's fallback is untouched.
- **Never narrows?** A generated equation that the strict route checks and
  the glued route can't would need the glued route to run out of something
  the strict one doesn't. The known asymmetry runs the other way (strict
  runs out of frames, SW-4896). Equations under binders already take the
  glued route, so this only makes closed ones the same. The lane should
  still check std's equation counts before and after (`--timings`, the
  `(equations)` rows): a generated equation that stops checking is silent,
  since generation that fails is skipped.
- **Alternatives rejected.** (a) Glued for every `Refl`: undoes SW-3930 for
  every test. (b) Try glued under a small budget first: the budget counts
  steps, and the cost here is in 3,000 steps (F2). (c) No kernel change,
  the elaborator wraps the proof (`Ann(Refl, T)`) so it isn't "`Refl`
  alone": works today, but leans on an accident of the rule.

Opus implements, Fable reviews (small). Expected 20 min.

### Stage 3: generated equations state their type (elaborator only)

Where the elaborator builds a statement for a lemma it generates, it writes
`Eq(Some(T), lhs, rhs)` with `T` the left side's type read back as written,
instead of `Eq(None, lhs, rhs)`: `equations.rs` 3613 and 4139, the
induction lemmas in `equations/induct.rs`, and `opaque.rs` 337. The kernel
then takes `infer_eq_typed` (`check.rs` 695-705): it checks `T`, evaluates
it glued, and checks each side against it, call against call.

- **Removes** C (2) and E (4, dev builds).
- **Kernel complexity:** none. `infer_eq_typed` exists and is the simpler
  of the two rules.
- **Spec text:** none in `docs/core.md` (the kernel doesn't change).
- **Soundness:** nothing to review in the kernel; it checks what it is
  given. The review is of terms: the moved hashes are an annotation as
  written against its normal form, as in SW-7439's review, section 2.
- **Never narrows?** The risk is the reverse of the usual: an equation that
  generated before and now doesn't (silent, as above), if `T` as written is
  refused where the kernel's own inference succeeded. `T` is the type the
  kernel would infer, so it shouldn't; the equation counts are the check.
- **Hashes:** every generated equation whose type holds a glued call moves
  (the type annotation only). Others don't: as written and unfolded are the
  same term when there is no call.

Sonnet could do this from a brief that names the four sites; Opus reviews,
since it changes generated kernel terms (D2364). Expected 30 min.

### Order and the end state

Stage 1, then 2, then 3. Stage 1 is independent and is the whole of
`pick`'s own cost. Stages 2 and 3 are the equations' cost and must come in
that order. After all three, on the probe: 0 computations (estimated).

End state: **the kernel computes a call only when a verdict or a checked
term needs its result.** Read-backs it uses up keep every call; the type it
writes into an untyped equation is still a normal form (question 3), and
the elaborator avoids that by stating types where it generates the
statement.

## 5. Open questions for Matt

1. **Stage 1 changes the kernel and its spec (a case's goal is read back as
   written). Go ahead?** It is the same move as SW-7434, which merged on a
   Fable review with no decision asked, so this may be the orchestrator's
   call by precedent; raised because the brief asks for every spec change.
   What the kernel accepts doesn't narrow, given the fallback on size and cost
   (section 4). **Recommendation:
   yes**, with a Fable review and the whole soundness set, as for SW-7434.

2. **Stage 2 lets the untrusted elaborator choose which of two routes
   checks a `Refl` body. Is that acceptable in the kernel's interface?**
   It adds no trust if the spec's claim holds that both routes accept the
   same statements; it does make that claim carry weight it didn't before
   (today the kernel alone picks). **Recommendation: yes.** The
   alternative with no interface change is (c) in stage 2, which I'd
   rather not build on.

3. **What should the kernel write as an untyped equation's type, in the
   end?** Three options:
   - (a) **As now** (the normal form, D1293), with the elaborator stating
     types where it matters (stage 3). The kernel doesn't change. An
     untyped equation a user's proof term reaches with a huge closed call
     in its type still computes it once.
   - (b) **As written.** A kernel change that reverses D1293 for this
     read-back and moves the hash of every declaration holding such an
     equation. It also has a narrowing risk I can see: conversion compares
     two equations' types (`value.rs` 7362-7369); inside a body checked
     under `unfolding f`, the type as written keeps `f x` where the normal
     form wrote `f`'s result, and evaluated where `f` is sealed, `f x` is
     stuck and no longer equal to it. So (b) would need a rule for sealed
     calls, which is more kernel, not less.
   - (c) **Remove `Eq(None, …)` from the kernel**: the elaborator always
     states the type. The kernel gets smaller (`infer_eq` goes). About 25
     sites in `crates/elab` build an untyped equation, and every hash
     moves.

   **Recommendation: (a) now.** (c) is the better end state for the trusted
   base and worth a ticket of its own, judged apart from this performance
   work; (b) I'd rule out.

## 6. Findings

- **F1 (elaborator, not this ticket).** On the plain `Bool` and `Nat`
  matches above (`g`, `h`), elaborating the definition itself still takes
  about 2.7 and 3.5 computations (421 and 552 ms of elab time at
  `tower 5 5`, least of three, noisy), where the family case (`pick`) takes
  0.3 ms. So a case that isn't on an indexed family still computes a huge
  number in its goal somewhere in the elaborator. Not sampled. Probe:
  `def g (b: Bool): Big ((tower 5 5) % 7) := match b with | True => base
  ((tower 5 5) % 7) | False => base ((tower 5 5) % 7)` after the probe
  file's first four declarations.
- **F2.** The step budget doesn't see big-number arithmetic: 37 s of kernel
  time in 3,072 steps. Any "try it under a small budget" design is blind to
  this cost, and a check that really must compute such a number runs for
  minutes with no `E-RESOURCE`. SW-7436 gave the elaborator's read-backs a
  word budget; the kernel has none. Giving it one would change what the
  kernel accepts, so it is a decision, not a fix; not proposed here.
- **F3.** `validate_marks` re-checks every installed type in dev builds and
  was 4 of the 11 computations. Stage 3 removes them; no change to the
  validator is proposed.
- **F4.** The doc of `dead_branch_big_number.rs`'s `FAMILY_GOAL` says the
  `C` arm's error "keeps the definition from the kernel". Once stage 1 is
  in, the test can use a `C` arm that checks, and once stages 2 and 3 are
  in, it covers the equations too; `docs/reviews/repros/SW-7444-goal.sw` is
  that source.
