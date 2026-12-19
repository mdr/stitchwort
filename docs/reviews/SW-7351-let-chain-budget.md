# SW-7351: a body with about 22 `let`s bound to `match`es runs out of resources

Fable paper lane, 19 Dec 2026. Diagnosis only: no code changed, nothing
built. Main's release binary at `4c392a2000`, copied to scratch;
`STITCHWORT_JOBS=2 nice -n 15 … check --no-cache --timings=all`, one run a
size, machine in use. Marks: **[measured]**, **[read]** (from the code),
**[estimate]**.

## Summary

- **It is exponential, not a long-chain problem.** The 500-line probe
  fails exactly as a 22-line one does: same error, same 86,654,931 steps,
  same 4.0 s. 21 lines pass (3.4 s); each line doubles the time.
- **The limit hit is the read-back size limit**, not the step budget:
  `a value was too large to write out (over 2,000,000 parts)`
  (`ResourceError::Size`, raised in `crates/core/src/value.rs:5989`),
  turned into the error at `cx.refined(…)?` in `check_num_case_tree`
  (`crates/elab/src/lib.rs:9233`). It is not one of the `Budget::limited`
  sites; two of those also run out on the way, harmlessly (below).
- **The chain is not needed.** 24 `let`s each `match a with | 0 => i | _
  => a + i`, none mentioning another, fail the same way. What matters is
  the number of `let`s in one body whose value is a `match`.
- **Cause.** Until a body is finished, a `match` in it is a call of a
  frozen unknown applied to *every* variable in scope, earlier `let`s
  included. So the k-th `let`'s value holds the values of all the `let`s
  before it. In memory they are shared; read back as a term they are a
  tree of about 2^k nodes. Each case split refines the whole context, and
  refinement reads every such value back and evaluates it again.
- **A real program can hit it**: a function with 22 `let x := match …`
  lines in one body, in any arrangement. Nothing in the repo is near that
  today; the cost is already visible at 16 (0.13 to 0.22 s) and 19 (0.6 to
  1.0 s).
- **Fix**: let refinement keep a value headed by an unsolved unknown as it
  is when its arguments are kept (`Unchanged::look` and
  `substitution_reach`, `crates/core/src/check.rs`). Nothing accepted
  today is refused. Two capped read-backs of the same values remain and
  will make long bodies slow rather than failing; they are a measured
  second step.

## 1. Reproducer **[measured]**

`gen.zsh match N` (SW-7339's generator) writes

```
namespace Match22

export def f (a: Nat): Nat :=
  let x0 := a
  let x1 := match x0 with | 0 => a | _ => x0 + 1
  …
  let x22 := match x21 with | 0 => a | _ => x21 + 1
  x22
```

| lines | result | elab ms | steps | largest read-back (nodes) |
|---|---|---|---|---|
| 10 | ok | 8.3 | 75,635 | 768 |
| 12 | ok | 29.2 | 269,518 | 3,072 |
| 14 | ok | 89.6 | 940,362 | 12,288 |
| 16 | ok | 218.6 | 2,953,713 | 49,152 |
| 17 | ok | 354.0 | 5,359,805 | 98,304 |
| 18 | ok | 602.5 | 9,960,693 | 196,608 |
| 19 | ok | 1,031.0 | 18,919,293 | 393,216 |
| 20 | ok | 2,166.6 | 36,561,221 | 786,432 |
| 21 | ok | 3,430.5 | 69,391,748 | 1,572,864 |
| 22 | E-RESOURCE | 4,111.0 | 86,654,931 | 2,000,001 |
| 25, 50, 100, 150, 200, 300, 400, 500 | E-RESOURCE | 3,999 to 4,049 | 86,654,931 | 2,000,001 |

The read-back column is 3 × 2^(n−2): it doubles a line. Steps grow about
1.9× a line. Every size from 22 up stops at the same point, the 22nd or
23rd `let`, so the length of the file beyond that is irrelevant. Kernel
time is 0.1 ms throughout and the checked term is 7 nodes a line: only the
elaborator is affected.

Independent `let`s (`gen2.zsh indep N` in the scratch folder: `let x{i} :=
match a with | 0 => i | _ => a + i`, the result `x{N}`):

| lets | result | elab ms | steps | largest read-back |
|---|---|---|---|---|
| 16 | ok | 132.7 | 1,548,303 | 32,768 |
| 19 | ok | 590.4 | 10,994,831 | 262,144 |
| 24 | E-RESOURCE | 2,537.5 | 54,431,932 | 2,000,001 |

Here the read-back is 2^(n−1). Controls: 24 `let`s each `if a == i then 1
else 2` pass in 0.7 s wall with nothing unusual, and 200 plain `let`s
followed by one `match` elaborate in 11 ms. So it takes `let`s whose
values are `match`es, and a `match` after them.

## 2. Which limit **[measured, read]**

`STITCHWORT_TRACE_RESOURCE=1` on the 25-line probe prints three resource
errors:

1. Two of kind `steps`, at `let`s 22 and 23, from `as_written::search`
   under `as_written::first` (`crates/elab/src/matching/as_written.rs:260`,
   the `Budget::limited` there, 1,000,000 steps a reading, `SEARCH_BUDGET`
   in `rewrite.rs:81`). These are the search for the scrutinee as written
   giving up; `first` treats that as "found nothing" and the `match` goes
   on to the usual test. Not the failure.
2. One of kind `size`, at `let` 23: `check_num_case_tree` ←
   `warn_unreachable_unless` ← `in_arms` ← `generalised_usual` ←
   `generalised_now` ← `check_match_once` ← `infer_match` ← `pure_let`.
   This is the error reported. The limit is the read-back's node limit
   (2,000,000), reached inside `Ctx::refined` → `kernel::refine_in` →
   `Rebuild::read_back` → `quote_folded`.

## 3. Why **[read, measured]**

**What a `let`'s value is.** A `match` in a body is not lifted to its
helper until the body is done. Meanwhile `lift::draft_with`
(`crates/elab/src/lift.rs:348`) makes a frozen unknown and returns it
applied to `spine(&cx.env[..base], &cx.lets)` (`lift.rs:692`): every
variable in scope that a split hasn't replaced, and, by design, every
`let` in scope ("so the call can pass a `let`'s variable, sharing its
value"). As a term that is `?m a x0 x1 … x{k-1}`, linear. Evaluated, each
`x{j}` is its value, itself `?m{j} a x0 … x{j-1}`. So

    size(x{k}) = c + size(x0) + … + size(x{k-1})  ≈  2 × size(x{k-1})

as a tree, whether or not the `match`es mention each other. In memory the
spines are shared, so the values themselves are small (k arguments each).

**Where the tree is written out.** Three places read these values back.
A sample of the 19-line run (973 samples in the body) splits the innermost
`match`'s 343 samples as follows, and each enclosing `match` shows the
same shape at half the cost (343, 176, 96, 50, 28):

| Site | Share of a `match` | Capped? |
|---|---|---|
| `check_num_case_tree` → `Ctx::refined` → `refine_in` → `Rebuild::substitute_same` → `visit` → `read_back` → `quote_folded` then `eval`, once for each arm (and dropping the copies in `restore_values`) | 265 of 343 (77%) | No: fails at 2,000,000 nodes |
| `generalised_read` → `as_written::first` → `search` → `messages::quote_folded` → `quote_folded_at_most` | 68 of 343 (20%) | Yes: 1,000,000 steps a reading, then treated as "nothing found" |
| `check_motive` / `lift_seeing` → `lifted_type` / `resolve_batch` → `captures` → `unrefine_body` → `unrefine_before` → `around` → `unify::cheaply` → `value_forms` | 10 of 343 here, plus 128 of 859 at the end of the body (15%) | Yes: `cheap_limits`, 100,000 steps and 10,000 nodes, then the `let` is not folded back |

**Why refinement reads them back.** A case split substitutes the matched
variable's value through the whole context (`refine_in`,
`crates/core/src/check.rs:2360`). Two things normally make that cheap,
and both turn these values down:

- `Ctx::refined` (`crates/elab/src/check/ctx.rs:298`) skips a variable
  bound before the split variable once `substitution_reach`
  (`check.rs:2434`) has vouched for it. That function accepts variables,
  constructors, equations and glued calls, and answers `None` for
  anything else (`_ => return None`), so a value headed by an unknown is
  `VarReach::Never`: never skipped.
- `Rebuild::visit` (`check.rs:2726`) rebuilds a variable's applications
  from their parts with a memo by spine address, but sends every other
  neutral to `read_back`, which keeps the value only if `Unchanged::check`
  accepts it. `Unchanged::look` (`check.rs:3091`) returns `false` at
  `Head::Meta` ("no metavariable, whose solution, read back, would be
  substituted in").

So for each arm of each `match`, every earlier `let` bound to a `match` is
written out as a tree by `quote_folded` and evaluated again. The result is
structurally the same value, now unshared, so the context also grows to
the size of the trees until the arm ends. The first value whose tree
passes 2,000,000 nodes ends the check: `x22` in the chain, `x23` in the
independent form.

The things the brief asked about, one by one:

- Each match's motive: not involved. The goal is an unknown type here
  ("motive can't be built yet, checked when lifted" in
  `STITCHWORT_TRACE_MATCH`), and every type in scope is `Nat`.
- The catch-all's fact `x ≠ 0`: not involved. It is recorded on the split
  variable only (`Apart`); the cost is the same in the `0` arm.
- `let`s unfolded into later types: no, into later *values*, through the
  helper call's spine. This is the cause.
- Zonk's fold-back: the third site above is its preparation (`around`
  computes each `let`'s normal form to fold solutions back to it); capped,
  so it costs time and never fails.
- Early admission of each helper: not involved (`preadmit` runs only when
  a body fails). The opposite matters: because helpers are *not* admitted
  until the body is done, their calls are unknowns rather than glued
  calls. Once lifted, the kernel sees `f.match a x0 …` as a glued call,
  which `substitution_reach` accepts, and checks the 21-line body in
  0.1 ms.

## 4. Could a real program hit it

Yes, and before 22. The trigger is the count of `let`s in one body whose
value is a `match` (number patterns or constructors alike: both go
through `draft_with`), with any `match` after them, itself one of them or
not. Ordinary `let`s in between don't help or hurt, and `if` doesn't
count. A step function or a parser that binds twenty-odd intermediate
results by `match` would fail with a message that names no cause the
author can act on; at 16 to 19 it checks but each further `let` doubles
the time (0.13 s at 16, 0.6 s at 19, 2.5 s or more from 21).

Nothing in the repo is close: the most single-line `let … := match` in one
*file* is 16 (`tools/fmt/src/Fmt/Rules.sw`), spread over many functions
(a `grep` count; a `match` on the line after `:=` is not counted).

## 5. The fix

No narrowing in either step: both only replace work by its known result.

### Step 1: refinement keeps a value headed by an unsolved unknown

`crates/core/src/check.rs`.

- **`Unchanged::look`**: at `Head::Meta(m)`, if `g.meta_solution(m)` is
  `None`, look through the spine as for a variable (`push_spine`, which
  already remembers spines by address) instead of returning `false`. A
  solved unknown still returns `false`.

  Why the value is the same one: substitution evaluates
  `quote_folded(v)` in an environment that gives every variable back. An
  unsolved unknown reads back as `Term::Meta(m)` applied to its
  arguments' read-backs and evaluates to the same neutral, so if the
  arguments are kept, the whole is rebuilt node for node. That is the
  argument the type's doc already makes for a variable head; the reason
  given there for turning unknowns down is the solved case only.
- **`substitution_reach`**: the same case, so `Ctx::refined` can skip the
  `let` on later splits without looking at it. The reach is cached
  (`VarReach`), so here it must stay true: accept only an unknown that
  unification never solves, which is what a helper's call is (frozen;
  solved once, by `resolve_batch`, when the body is done). The kernel
  crate can ask `meta_solution` but not "frozen", so this needs a method
  on the `Metas` trait defaulting to `false`, or a predicate passed in by
  `Ctx::refined`. The lane should check that no refinement runs on a
  context with cached reaches after `resolve_batch` solves the drafts, or
  clear the reaches there. `refine_in`'s debug assertion (a kept variable
  comes back unchanged) checks the two walks agree.
- **Fallback** if the cached part turns out awkward: the `Unchanged`
  change alone removes the failure. Each refinement then walks each
  `let`'s spine once (k arguments), about n³/3 steps for a body of n such
  `let`s in all: fine at 100, about 4 s at 500 **[estimate]**.

Effect on results: the refined context holds the same values as before,
shared instead of copied, so terms, hashes and messages should not
change; the lane confirms with the hash snapshots. The kernel is
untouched in behaviour: no unknown reaches it.

Cost with the cached reach **[estimate]**: each `let`'s reach is worked
out once, walking the spines below it; about n³/6 pointer visits for n
such `let`s if each walk starts its own `seen` set, 20 M at 500. Sharing
one `seen` set across a context's values in `Ctx::refined` makes it n².

### Step 2: the two capped read-backs, after measuring

With step 1 the probe stops failing, but each `match` past about the
20th still pays for two read-backs that run to their caps:

- `as_written::first`: up to 1,000,000 steps a reading. At the 21 M
  steps a second measured here, about 50 ms a `match`: 500 lines, about
  25 s **[estimate]**.
- `Elaborator::around` (`lift.rs:2485`): one `cheaply` per `let` per
  draft, cached per draft only, so n²/2 attempts of up to 100,000 steps
  or 10,000 nodes each. From the 19-line sample, roughly 2 ms a capped
  attempt: 500 lines, minutes **[estimate, weak: one sample]**.

Both give up today with a defined outcome (nothing found; the `let` isn't
folded back), which shows in elaborated terms, so the outcome has to stay
exactly the same. The change that does that for both: before the capped
read-back, count the value's read-back size over the *shared* structure
(a walk with a memo of each spine's and each field list's size by
address, linear in the value as stored), and where the count is more than
the cap could ever read (each node costs at least a step, so more nodes
than the step cap), return the over-budget outcome at once.
`examples/accept/let-chain-match.sw` records the same remedy for the
equation generator (SW-2512: "counts that size before building it").
This is the profile-first step: build step 1, run `gen.zsh match 100` and
`500` under `sample`, and fix what the profile shows, not this estimate.

### Not recommended now

- Passing fewer variables to the frozen unknown (only the ones the
  `match` uses). The spine is every variable because the captures are
  chosen when the helper is lifted; changing it changes helper signatures
  and hashes, and a true chain (each `match` using the one before twice)
  would still double.
- Keeping a `let`'s variable folded in values (a variable that unfolds
  on demand, as a glued call does). That is the end state that removes
  the whole class, including `examples/accept/let-chain-match.sw`'s, but
  it is a core language design: a proposal and Matt's decision first.
  Worth a ticket.

## 6. Tests for the fix lane

Smallest failing test: the 22-line chain above, as an accepted example.
Suggested, to leave margin and cover both shapes:

- `examples/accept/let-bound-matches.sw` (name to taste): one `def` with
  40 lines of `let x{i} := match x{i-1} with | 0 => a | _ => x{i-1} + 1`,
  and one with 40 independent `let x{i} := match a with | 0 => i | _ =>
  a + i`. Today both fail with `E-RESOURCE` (the 22- and 24-line probes
  show it, section 1); with step 1 they pass. New example, so its hash
  snapshot is recorded in the lane.
- A unit test beside `refine_in`'s in `crates/core/src/check.rs`, if the
  test helpers there can make an unsolved unknown: a context whose
  variable 1 is `?m v0`, refined at a later variable, comes back with
  `unchanged[1]`.
- For step 2, a step-count guard on the 40-line example (the `steps`
  column of `--timings=all`), in whatever form the existing guard tests
  use.

Named tests the change could break, for the lane to run by name: the
`refine_in` and `substitution_reach` unit tests in `crates/core`, the
SW-7086 guard (deep nested match), `examples/accept/let-chain-match.sw`
and `let-match-decided-after-retry.sw`, and the hash snapshots.

## 7. Estimate

- **Step 1**: Opus (it changes `Unchanged`, the kernel crate's
  value-identity argument for refinement, and is core language work under
  D2506). About 25 minutes of agent time, from similar small core changes
  with one new example. Fable or Opus review of the `Unchanged` doc's
  argument as amended, since a mistake there is silent.
- **Step 2**: Sonnet from a brief naming the two sites, after step 1 is
  merged; about 30 minutes including the profile. Skip it if the profile
  shows 100 lines checking in well under a second and nobody needs 500.

## 8. Not done, and caveats

- Nothing was built, so step 1's effect is argued from the code and the
  profile, not measured. In particular the claim that no other uncapped
  site reads these values back rests on one 19-line sample in which the
  three sites account for all 343 samples of the innermost `match`; a
  site too cheap to show there could still surface at larger sizes. The
  40-line example and the 100- and 500-line probes will show it.
- One run a size, machine in use; the sampled runs are slower than the
  quiet ones, so shares are quoted from samples and times from quiet
  runs.
- Constructor `match`es were not probed separately; they take the same
  path through `draft_with` and `Ctx::refined` **[read]**.
- Probes and profiles are in the session scratch folder under `SW-7351/`
  (`gen.zsh`, `gen2.zsh`, `run.zsh`, `prof.zsh`, `sample19.txt`,
  `sample21.txt`, `match_25/trace.log`).
