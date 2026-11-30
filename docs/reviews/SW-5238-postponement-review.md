# Review: lane/SW-5238 (SW-5238 decision through a let's value, SW-5239 rule retry)

Reviewer: Opus paper lane, 30 Nov 2026. Read only; probes run with the lane's
release binary (`target/release/stitchwort`, built 12:24) and main's, copied to
the scratch folder. Commits reviewed: `ee90ef48c`, `f2b16bec4`.

## Verdict

**Merge with fixes.** SW-5238 (check.rs) is right and small; one cheap guard is
worth adding. SW-5239 (the retry) works for its examples, but two things
contradict its own claim that "programs that check today keep their terms": the
retry runs *before* tactic_or_wait's wait fallback, and the older checks it
resumes create new items that the rule's settle then defaults. Both have small
fixes (F1, F2). The exception to invariant 3 is written only in `queue.rs`; it
belongs in the design note, and since the review that wrote invariant 3 called
it non-negotiable, the wording is probably a D question for Matt (F5).

## SW-5238: `decision_blocker` at `Depth::Value` (check.rs:9338-9345)

Correct. At `Depth::Value` the placeholder search already goes through the
proposition's value (`unfilled_in(cx, &cx.eval(term))`, :9322); the dictionary
search now does the same, so `big x` with `let big := e => e.snd > 1` waits for
`>`'s dictionary and is decided as `Nat.leq 2 x.snd`, as the annotated let is.
`quote_folded` keeps global calls folded and falls back to the as-written form
when too large, so it never unfolds a definition's body: the cost is the size of
the proposition with local values substituted.

**F3 (low, cost). check.rs:9338-9356.** The new eval+quote+zonk runs whenever
`operator_dictionaries` is non-empty, and that map keeps a dictionary after it
is solved (it is only trimmed on restore, `state/attempt.rs:335`, and cleared at
the attempt's end). So in a declaration where one operator once had an unknown
type, every later `Bool` decision at `Depth::Value` quotes its proposition's
value, twice when something is waiting (`unsolved()` is called again after
`solve_ready_instances_keeping`). Fix: before quoting, return `Ok(None)` when no
noted meta is still unsolved (`noted.keys().all(|m| meta_solution(m).is_some())`).
That makes it free in the common case, like `unfilled_in` ("free while nothing
waits"). How often it fires today is unmeasured; a `STITCHWORT_TIMINGS` run of
`crates/bench/tests/check_work.rs` (the SW-1051 case) would show it.

**F4 (low, behaviour change, intended).** A program accepted today that decided
such a `let` before its dictionary was known gets a different term (now
`Nat.leq …` instead of the dictionary's decider), so its hash moves. That is the
fix, but the lane reports only that the existing snapshots didn't move. The
verifier should re-record nothing and run hash_stability for prelude, examples
and projects (term-changing lane); whole-AoC and roguelike acceptance is left to
Overmind's rolling check.

## SW-5239: the rule retry (queue.rs:952-1021, :1678-1750; rewrite.rs:846-861)

Mechanics are sound: the `before` snapshot restores the queue between the two
runs (invariant 5), `rule_needs_older` is saved and restored around each run so
nested tactics don't leak into the outer one, `rule_resumes_older` is cleared on
every exit path (no `?` between set and clear), `Decl::reset` clears both flags
per declaration, running items are never picked (`waiting(i)` is `Some` only
when waiting; invariant 4), and creation order makes it deterministic.

**F1 (medium, accepted programs can change). queue.rs:958.** The retry is
inserted *before* tactic_or_wait's fallback. Today a rewrite that fails while its
goal holds a pending unknown waits (`search_pending_in`) and runs again at a
resume point, by which time the older `.snd` has usually been resumed in creation
order, so it succeeds then. With the change, `run_resuming_rule_dependencies`
retries first, at once, against a goal that still holds the unknown. If the
retry succeeds, the tactic never waits. The proof is found with less known: a
different occurrence matched, or an occurrence hidden by the goal's placeholder
missed, gives a different term. If the retry runs out of resources, its fatal
error is returned (:1016) where today the rewrite would have waited and
succeeded. So "only failures retry" is not "only programs that fail today".
Scenario: `rewrite List.lengthFilter xs big` (with `let big := e => e.snd > 1`)
against a goal that also mentions a waiting number literal or `.field`: today
first run fails, `tactic_or_wait` queues a `WaitingTactic`, and it succeeds at
W4; on the lane it is retried and closed early. (I couldn't build a probe that
reaches the wait path in the time; `p1a.sw` with an annotated `let` goal checks
the same on both binaries, with no `tactic waited` and no `rule resumed older`.)
**Fix:** retry only where today's error is final: in `tactic_or_wait`, after
`before.restore`, when `search_pending_in` is `None`. Do the same in
`WaitingTactic::resume` when it is about to return `Err(e)` (see F6). Then the
claim holds exactly, except for F7.

**F2 (medium, invariant 7 breach; debug-assert panic). queue.rs:1735-1748 with
:1826-1898.** `resume_rule_dependencies` resumes older items and then calls
`settle_rule(cx, from, metas)`. Anything an older item queues while it resumes
goes at the end of the queue, at an index at or after `from`, so `settle_closed`
counts it as one of the rule's own checks. It then (a) applies defaults to it
(Nat for a number literal, the field-name rule for a record literal) and
(b) runs `assert_rule_closed`, whose `debug_assert!` requires each defaultable
waiting item to wait on a meta made inside the rule. An older `.field`'s
resumption re-elaborates its kept syntax (invariant 6), so it can queue such an
item. Scenario: `let f := e => e.push 1` with `e: Stack ?a`, `Stack.push: Stack a
-> a -> Stack a`, where `?a` is fixed as `Int` only later in the declaration.
Resuming `.push` inside the retry queues the literal `1`, waiting on `?a`, which
was made outside the rule. In release, `settle_rule` makes it `Nat`, so `?a :=
Nat`, and the later `Int` use is a type error at the wrong place. The annotated
let gives `Int`. In debug builds the assertion fires. **Fix:** note
`q.len()` before each round of older resumes and settle the rule only over the
rule's own range: either settle `[from, before_round)` with defaults and resume
the new tail without defaults (steps 1-2 only), or record the indices the older
items queued and leave them out of `apply_default` and `assert_rule_closed`.
Add an example once a std type gives a short reproducer.

**F6 (low-medium, gap). queue.rs:1037-1049.** `WaitingTactic::resume` calls
`(self.run)` directly, so a rewrite that first waited (its goal had a pending
unknown) and is resumed later gets no retry. A rule elaborated there can also
set `rule_needs_older` with no wrapper to clear it. That is harmless at the end
of the declaration (`Decl::reset`), but when the waiting tactic is resumed at a
W1 inside another tactic's run, it makes that enclosing tactic retry for
another tactic's rule. Same for `infer_rewrite` → `rewrite_at`
(check.rs:3046, `rewrite p at t` in infer position), which doesn't go through
`tactic_or_wait`. **Fix:** route `WaitingTactic::resume` through the same
helper (only on its final-error path, per F1), and save and restore the flag
around `infer_rewrite`.

**F7 (low, accepted programs can change; document). Try-and-undo sites.** A
tactic's final error goes up to any enclosing try-and-undo site, which today
then takes its other reading. With the retry the first reading can now succeed.
Example: a record update `{ s | items = xs, ok = rewrite … }` is checked first
with the type kept and only on failure with a fresh parameter (syntax.md,
"An update"); a `rewrite` inside it that needed the retry used to send it to the
second reading, and now the first one wins. The `if` condition's Bool reading
and comparisons beside Bool hold tactics only in odd code, so I'd accept this
and say so in the note, not gate it. On whether resuming leaves state the outer
undo doesn't restore: queue, metas, goals and steps are all in `Snapshot`, and
`Decl` fields aren't (by design). The two new `Decl` flags are restored by hand
and correct (F6 aside). `hole_log` is the outer rule's while older items resume
(rewrite.rs:837 restores it before `settle_rule`), so in `rewrite (… rewrite …)`
an older item's holes could be logged as the outer rule's premises. Their
`level` filter (:864) would usually drop them. Very unlikely.

**F8 (low, scope). queue.rs:1720-1750.** During the retry, *every* rule in the
tactic resumes *every* ready older check, not only what it depends on. That
covers nested tactics, rules in older `WaitingTactic`s resumed inside the rule,
and rewrite's own internal attempts (`flipped`, guards, as-written,
rewrite.rs:590, :1150, :3140), which restore between them. The doc explains why
(dependency chains through decisions). It is fine for a failure-only path, but
the exception is wider than "what the rule depends on". If F1 is applied, the
reach matters less. Optionally limit it to older items that `rule_depends_on_older`'s
first loop can reach transitively.

**First-error reporting (:1011-1016): right.** Returning the first run's error
when the retry also fails keeps today's message, and the outer `before.restore`
undoes the retry's state. Returning a fatal error from the retry is the one
exception (F1).

**F5 (design note). docs/proposals/postponement.md §5.1 invariant 3 / §5.6.** The
diff doesn't touch the note; the exception appears only in `queue.rs`'s module
doc. Invariant 7 got a "Restated by D2087" line for its rule exception, and
invariant 3 should get the same. Suggested wording: *"Exception (SW-5239): when a
`rewrite` fails while one of its rules depends on a check queued before it,
whose blocker is solved, and the failure would otherwise be final, the rewrite
is run once more with every ready check from before the rule resumed inside the
rule's elaboration. The older checks see what the declaration has fixed so far,
the rule included. Nothing that succeeds or waits today takes this path."* The
last sentence is true only once F1 is fixed. The review called invariant 3
non-negotiable, so whether to restate it is Matt's. Recommend a D question at
merge (rec: yes, with F1 so the exception only turns rejections into
acceptances).

## Do arithmetic and cases have the same gap?

**Yes, for `arithmetic`/`algebra` facts: reproduced.** `Elaborator::settled_fact`
(queue.rs:1759) settles a fact as a rule is settled (`settle_rule`) but never
sets `rule_needs_older`, so the retry doesn't apply. Probe `p2.sw`:

```
theorem sqBig ∀ (n: Nat): n * n ≥ n * 1 := ?
theorem viaFact ∀ (x: (Nat, Nat)): x.snd * x.snd ≥ x.snd :=
  let get := e => e.snd
  arithmetic [sqBig (get x)]          -- E-ARITHMETIC on main and lane
theorem viaFactAnnotated … := let get := (e: (Nat, Nat)) => e.snd; arithmetic [sqBig (get x)]   -- checks
```

Worth a ticket: call `rule_depends_on_older` and `resume_rule_dependencies` from
`settled_fact` too, sharing the code. The goal side of `arithmetic` is covered by
the wait path already (a placeholder in the goal makes it wait). I didn't probe
`cases` on a scrutinee through such a `let`. It uses `tactic_or_wait` and sets no
dependency flag, so it is probably the same gap if its scrutinee is settled
closed; a probe in the same ticket would settle it.

## Tests

The two examples cover the intended cases, and the snapshots are new files only.
Missing: an example for F2 once a short reproducer exists; a reject example
showing that a retry which also fails reports the first error (the
`E-REWRITE-NOTHING` above, from `p1.sw` on main, is a ready one: on main
`plain` fails, so a variant that still fails on the lane, such as a rule that
can't match even settled, would pin the first-error path).

## Probes (scratch `r5238/`)

- `p1.sw`: `plain` (the lane's countsByRule shape) fails on main with
  E-REWRITE-NOTHING, checks on the lane (`1 rule resumed older`); `viaGoal`
  (annotated let goal) checks on both.
- `p1a.sw`: `viaGoal` alone: identical queue stats on both binaries.
- `p2.sw`: the arithmetic-fact gap above, on both binaries.
