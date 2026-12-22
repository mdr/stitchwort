# Review of SW-7455: as-written read-backs fall back when too large

Fable, 22 Dec 2026. Branch `lane/SW-7455`, code commit `aa481031a3`.
Background: `docs/reviews/SW-7434-review.md`, and F1 of the SW-7450 review
(on `lane/SW-7450`). Compared throughout with the commit before SW-7434,
`c5bc5f25a3` ("base"), and with `main` at `f93bf6f790`.

## Verdict

**Sound. Merge.** One doc sentence (F3) is worth adding as a fixup; F1 and
F2 are follow-ups, and F1 has a choice in it that is Matt's.

At every changed site the branch does what `main` does, and where `main`
refuses for size it does what base did. So each result is one that an
earlier, reviewed kernel gave, and no program `main` accepts is treated
differently. Every program I found that base checks and `main` refuses now
checks (14 of them). Nothing I tried is refused that base accepted.

- **F1 (medium, a follow-up; the choice is Matt's):** a value holding both
  a huge discarded argument and a huge number hangs, as it did on base.
  `main` refuses it in 2 s. The fallback is all or nothing for the value:
  it computes the call that drops the tree, and with it the number SW-7434
  was written to leave alone.
- **F2 (low to medium, a follow-up):** the cost the lane reports is real and
  is per arm and per hypothesis, about 0.55 s for each write-out that
  fails. It reaches the default step limit only after about 5,000
  failures in one definition, roughly 45 minutes, so in practice it is a
  slowness, not a refusal. A cheap fix exists for part of it.
- **F3 (low, doc):** `docs/core.md` is accurate but doesn't say what the
  fallback costs or that it computes everything else in the value too.
- **F4 (low, not checked further):** an operation with fewer steps left
  than the size limit never reaches the fallback.

## The change

`value::quote_as_written_or` (`crates/core/src/value.rs` 5730-5748) reads
back as written and, on `ResourceError::Size` with the operation not
exhausted, calls the read-back it was given. `Rebuild::read_back`
(`crates/core/src/check.rs` 3020-3027) uses it with `quote_folded` for
`substitute_in` (2306), `refine_in` (2371), `substitute` (2519) and
`reread_in` (2540), and with `quote` for the new `reread_kept` (2549),
which `families::enter` now calls (`crates/elab/src/families.rs` 953). In
`crates/elab/src/check/messages.rs`, `quote_or_written` (1332-1341) and
`quote_folded` (1411-1419) use it where the first read was cut short.

## 1. Soundness

**Both read-backs are terms for the value.** They differ only in which
glued calls are written as the call and which as the unfolding, and a call
means its unfolding. This is the argument of the SW-7434 review, unchanged.

**The stronger argument is by cases.** The fallback at each site is the
read-back that site had at base:

| Site | Base | `main` | Branch |
|---|---|---|---|
| `substitute`, `substitute_in`, `refine_in` | folded | as written | as written, else folded |
| `reread_in` (a case's goal per branch) | folded | as written | as written, else folded |
| `families::enter`, context and goal | `reread`, unfolded | `reread_in`, as written | as written, else unfolded |

(Base: `git show c5bc5f25a3:crates/elab/src/families.rs` 939-945, and the
`Readback::Folded` arm the branch's history removes from `read_back`.) The
fallback is taken only where `main` returns the size error, so the branch
never gives a result that neither `main` nor base gives, and it changes
nothing for a program `main` accepts.

**Sealed definitions and `unfolding`.** The fallback runs inside the same
call, at the same point, under the same transparency set, gluing mode and
kernel flag as the first attempt. A sealed definition's call is neutral,
not a glued call, so neither read-back unfolds it. Unfoldings the fallback
forces are kept in the calls with the modes they were computed in
(`Kept::fits`), as for any forcing.

**Mixed representations.** `reread_kept` rebuilds constructors field by
field and reads a too-large field back unfolded, so a `Succ` can end up
around a number. The constructor rebuild already normalises that
(`check.rs` 2983-2990, `native::ctor` where the new first field is a
number), so the value is the one evaluating the term would give.

**Verdicts.** The terms from these read-backs are evaluated again and
never put in a checked term (`check.rs` 3291-3293), so no hash can move;
the lane reports the snapshots unmoved, and I did not rerun them. In the
elaborator, `quote_folded`'s term can go into an elaborated term, but the
new path is reached only where the old code returned the size error.

One thing can change besides a refusal: an elaborator route that used to
decline on a caught size error and now succeeds. The result is still a
deterministic function of the source and the limits, and I found no
example.

**Repeated read-backs.** Which read-back is used depends on the value, the
solved unknowns and the size limit, never on what has been forced, since
as written no call is looked into. So two reads of one value agree unless
the limit differs, which already held on `main` for
`quote_or_written_by_size`. Nothing compares the resulting values by
identity: `Unchanged` is asked before the read-back and is not told about
a failed one, and the conversion memos key on the values they are given.

## 2. The failed first attempt

What `quote_as_until` does before returning `Size` (`value.rs` 6072-6078):

- **Steps:** charged and kept, by design.
- **`too_large` and `ran_out_in`:** set by the failure, put back by
  `quote_as_written_or` (5742-5743) before the fallback runs. The two
  take-then-set pairs at 5735-5738 only read the notes.
- **`peak_readback`, `open_counts`, the foresight counter:** updated.
  These are statistics; a profile will show a 2,000,001-node read-back.
  The doc comment's "leaves nothing behind but the steps" is right for
  anything that affects a result.
- **Memo tables, unknowns:** a read-back as written solves nothing and
  forces no call, so there is nothing to undo. The partial term is
  dropped.

**The condition is right.** `Size` is raised in one place, by the read-back
whose own node count passed the limit, and is returned synchronously, so
it cannot belong to an enclosing operation. Running out of steps returns
`Work`, the stack `Depth`, a deadline `Deadline`, cancellation
`Cancelled` (`budget.rs` 46-65); none match. The `exhausted().is_none()`
guard covers an operation that ended while the read was running. There is
no memory limit to swallow. The core test
`only_a_term_too_large_is_read_back_another_way` pins this.

## 3. Completeness

Release binaries, `check --no-cache`, `STITCHWORT_JOBS=2`, wall-clock
seconds for the whole run (start-up is about 0.6 s of each).

| Probe | Base | `main` | Branch |
|---|---|---|---|
| the six in `probes-narrow` | all check | `goal-family`, `hyp-family` refused | all check, 0.6-1.6 |
| nested family matches, tree in a hypothesis and the goal | 1.3 | refused | 3.2 |
| four hypotheses (two plain, a function type, one on the index) and the goal | 1.2 | refused | 3.7 |
| recursive over the family | 1.3 | refused | 2.1 |
| mutual recursion, function-typed hypothesis | 1.3 | refused | 3.4 |
| hypothesis used in the arms, one by a nested match | 1.1 | refused | 2.5 |
| the tree not dropped by the inner call (`ignore True (keep True t)`) | 1.2 | refused | 2.3 |
| six arms, function-typed hypothesis | 1.2 | refused | 4.6 |
| a huge number inside the dropped tree | 1.9 | refused | 3.3 |
| two calls, each under the limit, together over it (plain, nested, family) | 1.1-1.4 | 3.4-6.7 | 3.4-6.7 |
| three such calls, nested match on the goal, on a hypothesis | 1.8 | 2.7, 8.6 | 1.6, 9.0 |
| three such calls, family match inside a plain one | 1.4 | refused, 10.6 | 13.0 |
| **huge number beside the tree** (`Big (tower 6 3 % 7) tree`; family, plain, function type) | **hangs** | refused, 2 | **hangs** |
| recursive call passing a lambda at the huge function type | over 100 | refused, 3 | over 100 |

The "two calls" and "three calls" rows are the lane's unchecked item: a
refined value that held `0` at base now holds the kept call, and bare
`quote_as_written` calls in `matching.rs`, `induct_match.rs` and `unify`
read it. None of my shapes is refused. They are slower than base, which is
SW-7434's cost and the same on `main`. I did not read every one of those
call sites, so this is evidence from probes, not a proof that none can
meet a too-large kept call.

The last row is slow on base as well and is not this change's; see
follow-ups.

### F1: a huge number beside a huge discarded argument

```
def f (m: Nat) (b: Big (tower 6 3 % 7) <ignore True t40>) (v: V Nat m): Nat :=
  match v with | N => 0 | C x xs => 1
```

The hypothesis's type is read back whole. As written it is too large, so
it is read back unfolded (family) or folded (plain match on a variable it
mentions, or a function type), and both compute `tower 6 3 % 7`, since it
steps at once. Big-number work is not charged to the step limit by
default, so this does not end in any reasonable time: I stopped it at 20 s
and 100 s. Base does the same; `main` refuses in 2 s.

The lane's test for this combination
(`a_huge_argument_a_call_drops_is_not_written_out_beside_a_large_number`)
passes because `tower 4 3` is small enough to compute. It shows the
fallback is reached, not that a huge number survives it.

Against base this is no regression, and by D3688 the refusal on `main` is
the fault being fixed. But a hang is not acceptance either. The choices:

1. Merge as it is: the combination behaves as before SW-7434. **My
   recommendation**, with the follow-up below.
2. Bound the fallback by the words allowance and report the size error if
   it is cut short: the combination stays a 2 s refusal. This refuses
   again whatever needs more than the allowance (2,000,000,000 words) to
   compute, which base accepted.

The end state that needs neither is a read-back that decides call by
call: keep a call as written unless its own arguments are what is too
large. That is a design question for `docs/proposals/kernel-kept-calls.md`,
not a fixup.

## 4. The cost

Measured: six arms with one function-typed hypothesis take 4.6 s against
1.2 s at base, so about 0.55 s for each write-out that fails; the lane's
30 arms in 26 s agrees. Each failure is 2,000,000 steps and as many
allocations.

**Can it reach the step limit?** The default is 10,000,000,000 steps an
operation (`budget.rs` 436), so about 5,000 failed write-outs in one
definition, around 45 minutes. A definition gets there only with something
like 30 arms each holding a 30-arm match under six such hypotheses. So it
can in principle refuse what base accepted, but any such program is
unusable for its run time long before that. A host deadline (the language
server, the playground) would be reached much sooner; I did not measure
that.

**Acceptable now?** Yes. `main` refuses all of these outright, and nothing
`main` accepts is slower: the two-calls probe takes 3.4 s on both.

**A small fix, for a follow-up.** The read-back already has a look-ahead
that counts a lower bound of the nodes over the shared structure
(`Floor`, `value.rs` 6256-6340), used at node 512 to foresee running out
of steps (6080-6088). The same count going past the size limit means the
read is certain to end in `Size`, so it could fail there, after 512 nodes
instead of 2,000,000. That is safe: it only reports sooner an error that
is certain. It covers the plain cases (`Big 0 <tree>`), but not a tree
under a binder: `Floor` counts a function type's codomain as nothing
(6274-6275), so the lane's 26 s example, a function-typed hypothesis,
would need the count repeated when a closure's body is entered.
Remembering "too large" for a value across arms is the other route; the
context values are shared between arms, but the memo would have to live
in the case being checked and hold its keys alive. Neither belongs in this
merge.

### F4: fewer steps left than the size limit

Where the operation has fewer steps left than nodes to the limit, the
look-ahead ends the first attempt with `Work` (6215-6221), or it simply
runs out, and the fallback is never tried. That is the documented rule
(steps are never a reason to retry), and it only matters inside a
step-limited attempt or in the last 2,000,000 of an operation's steps. I
did not look for an elaborator attempt that calls substitution under a
step limit.

## 5. `docs/core.md`

The new sentences (line 294) are accurate: the price of as-written, the
fallback to `quote_folded`, only on size, and that it changes no verdict
but a resource refusal. Missing, and worth one or two sentences (F3):

- the failed attempt's steps stay charged and are spent again at each
  branch;
- the fallback computes every call that steps at once in the value read
  back, not only the one that was too large, so a huge number beside it is
  multiplied out as before SW-7434 (F1).

`reread_kept`'s unfolded fallback serves the elaborator's index unifier
and is described at its definition; it needs no line in the kernel spec.

## 6. Do the new tests fail without the fix?

- `dead_branch_big_number`: I ran each definition of the two new tests as
  a file against `main`'s binary. All five are refused with the size error
  (`familyGoal`, `familyHypothesis` as the given probes;
  `functionHypothesis`, `mentionsMatched`; and the beside-a-number one with
  `STITCHWORT_READ_WORDS=100`) and check on the branch.
- `rebuild::` in core: the two new tests call `reread_kept` and
  `quote_as_written_or`, which don't exist on `main`, so they can't be run
  there. I did not build a variant with the fallback removed.

## Tests run

Release, one at a time, two threads, `nice -n 19`:

- `stitchwort-cli`, binary `tools`, `dead_branch_big_number::`: 9 passed.
- `stitchwort-core`, `rebuild::`: 13 passed.
- `stitchwort-cli`, binary `running`, `examples::soundness`: 1 passed.

## Not checked

- Hash snapshots (the lane reports them unmoved).
- Every bare `quote_as_written` site in the elaborator, read line by line.
- The cost under a host deadline, and step-limited attempts (F4).
- A build with the fallback removed, for the core tests.

## Follow-ups

1. F1: per-call fallback, or Matt's choice between a hang and a refusal
   for a huge number beside a huge discarded argument.
2. F2: foresee the size refusal with `Floor`, including under binders.
3. F3: the two doc sentences.
4. Not this change's: `count k (i => MkBig 0)`, where the parameter's type
   is a function type holding the tree over the matched variable, takes
   over 100 s on base and on the branch (probe `rec-count.sw`). Not
   investigated.

Probes: `review-7455/p/` in the session's scratch folder, made by
`gen.zsh` there and run by `run.sh`.
