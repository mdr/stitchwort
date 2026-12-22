# Review of SW-7436: read-backs stop at a big-number word budget

Reviewer: Opus, 22 Dec 2026. Branch `lane/SW-7436`, commit 31c90be054
(`Budget::limited_words`, `READ_WORDS` = 2 G words, `within_read_work`
used by `check::quote_or_written` and `check::quote_folded`), plus the
review's fix 703ba61739.

**Verdict: merge** (with the review's one fix, already committed on the
branch). One medium finding, below, goes to a follow-up ticket: it is the
same kind of fallback the existing 2 M step cap already allows, and it
makes no check fail. Nothing here is Matt's to decide.

## 1. Decisions made from a cut-short read-back

The elaborator's `quote_or_written` has about 90 callers and its
`quote_folded` about 300, across 60 files. Every one of them already gets
the fallback, calls as written, when a read takes more than `READ_STEPS`
(2 M) steps. The branch changes only *when* that fallback happens: also
after 2 G words of big-number work. It changes nothing about *what* the
fallback is. So a caller that is wrong with the new trigger was already
wrong with the old one. But the set of inputs that reach the fallback is
new: a read that takes few steps but makes huge numbers used to be read in
full on main, every time.

Most callers use the term only where any convertible term will do: in an
elaborated term, an equation's statement, a goal or a message. Some use it
to make a decision:

- **Scans for unknowns** (`Term::Meta` in `effects.rs`, `cases.rs`,
  `lift.rs`, `interfaces.rs`): safe. A call written as written keeps its
  arguments, and unknowns are only ever in the arguments, never in a
  definition's body.
- **`mentions(i)` and `mentions_copy` scans**: also safe for variables,
  which also appear only in the arguments.
- **`performs_abilities`** (`equations.rs:6015`): **changes its answer.**
  It looks for `Comp`, `CompIn`, `CompD` or `Delay` in the parameter and
  result types, read back by `quote_or_written`. A type-valued function
  whose computed result is a computation type, but which can only be
  computed through a huge number, is now read as the call. The call
  doesn't mention `Comp`, so the definition is judged to perform no
  abilities. Probes, comparing main's binary with the branch's:

  ```
  def T (n: Nat): Type := match n with
    | 4 => Nat -> {Fail} Nat
    | _ => Nat

  def h (k: Nat): T (tower 6 3 % 7) := match k with   -- tower 6 3 % 7 = 4
    | 0 => n => n
    | Succ j => n => j
  ```

  `stitchwort doc Probe.h` on main: "Equations: none generated ... it
  performs abilities ... not stated by equations in stage 1a". On the
  branch: `Probe.h.eq1  Probe.h 0 = (n => Done n)` and `eq2`. These
  equations were admitted by the kernel, so they are true, but they are
  the stage-1a case the design declines, and they show the internal
  `Done`. With a parameter instead (`(x: T (tower 6 3 % 7))`), main
  generates no equations and the branch generates `g.eq1`/`g.eq2` taking
  `(x: Nat → {Fail} Nat)`. With `tower 1 3`, both binaries agree and
  generate none. The same mistake should follow on main from a type-valued
  call that takes over 2 M steps. My probe of that (`spin`, 3 M steps)
  stopped earlier on both binaries with `E-RESOURCE` depth, so I couldn't
  show it on main.

  **Severity: medium, not a merge blocker.** Nothing unsound happens and no
  check fails: the definition gets extra kernel-checked equations. The
  input is contrived, and main took 18 to 50 s on it. **Follow-up:** when
  `quote_or_written` returns `true` (as written), `performs_abilities`
  should answer "performs" (skip the equations, with an honest reason)
  whenever the written term still holds a call whose result is a sort,
  since such a call could compute to a computation type. Number-valued
  calls, such as the ticket's `tower 7 3 % 7` in a hypothesis, can't, so
  the ticket's case keeps its equations.
- **`probe_row_in`** (`equations.rs:3193`) reads back only the type term of
  a `define`d special parameter. It decides nothing, so it is safe.
- **`effects.rs:6850`** (`mentions(found) && !mentions(expected)`) chooses
  a note in a message. That is cosmetic.

I didn't look at all of the roughly 400 call sites one by one. The
argument above covers them by kind: a call written as written hides only
what its unfolding would add, never unknowns or variables. The callers at
risk are those that test the term for the *head* of something only an
unfolding would show, as `performs_abilities` does. A grep for
`quote_or_written` or `quote_folded` near a check of a `Term::Def`,
`Term::Data` or `Builtin` head finds two such checks: `mentions_computation`,
and `auto.rs`'s `mentions_match`, which looks in a `quote_folded` read for
a lifted `match` helper. It decides whether `auto` reports that it can't
find a decision for a spelled-out `match`. A helper hidden behind a
huge-number call would be missed there, so `auto` would fail with a less
specific message rather than a different result. That one is low. The
`matches!` heads in `interfaces.rs` and `queue.rs` test values, not the
read-back. The follow-up should check these files again.

## 2. Narrowing (D3688) and proofs using the equations

There is no proved tool here, so D3688 doesn't apply directly. Could
something that checks on main fail now?

- `theorem t (x: Nat) (h: x = tower 6 3 % 7): x = 4 := arithmetic` checks
  on both binaries (branch 9 s, main 8 s). `arithmetic` doesn't depend on
  the hypothesis being read back as a number. With `tower 5 3`, below the
  cap, both pass in 2 s.
- Equations now state an as-written call (`tower 6 3 % 7`) where main
  stated the computed remainder. A proof that applies or rewrites with them
  meets them up to conversion. The unifier's own `within_read_steps`
  callers are unchanged and still compute. So only a proof that depends on
  the exact syntax of a huge-number remainder inside an equation could
  differ, and on main each such read cost seconds. I found no such
  construction.
- The lane's `dead_branch_big_number` tests pass on the branch (run by the
  lane; not rerun here, since my probes cover the same path).

## 3. `Budget::limited_words`

- **Nesting with `limited` (steps)** in `within_read_work` (steps outside,
  words inside): correct. A stop on words is taken back by
  `limited_words`, after which `limited` sees no stop and returns
  `Some(None)`, which flattens to `None`. A stop on steps leaves
  `read_words_out` false, so `limited` takes it back as before.
- **Nested `limited_words`**: the inner allowance is `min(outer left,
  words)`. The outer allowance is reduced by what the inner one used. When
  the outer allowance was the binding one (`o <= words`), the stop
  propagates and the outer call takes it back. This is correct, and the
  lane's unit test covers it.
- **Bug, fixed in 703ba61739 (low):** `number_words` set `read_words_out`
  before calling `run_out_of_words`, even when the operation had *already*
  run out (of its own steps, say). `limited_words` then saw "out" and
  `exhausted == Work`, cleared the operation's own stop and returned
  `Ok(None)`. The read-back would then fall back instead of passing the
  error on, contrary to `quote_or_written`'s documented behaviour. This
  needs a native operation to run after the stop with no step in between,
  so it is unlikely in practice, but it is the same guard `Budget::limited`
  has (`work > cap`). The flag is now set only in `run_out_of_words`'s own
  stop. The new test,
  `budget::tests::a_part_over_its_words_after_the_operation_ran_out_keeps_it_out`,
  fails without the fix (`left: Ok(None), right: Err(Work)`) and passes
  with it.
- **"Counted apart from steps"**: holds. With `count_number_words` off (the
  default), words cost no steps. With it on (the counterexample search),
  words both use up the allowance and count as steps, as before. Either
  one may stop first, and each stop is taken back only by its owner.
  Deadlines and cancellation are polled in `slow_step` and are untouched;
  `limited_words` takes back only `Work`.
- **Not saved by `attempt`/`operation` (low, note only):** an attempt
  started inside `f` that goes over the allowance has its `exhausted`
  restored when the attempt ends, but `read_words` stays at `Some(0)` and
  `read_words_out` stays true. The rest of `f` then stops at its first
  big-number operation. The only attempt reachable inside a read-back is
  `force_unglued` (debug instrumentation, `STITCHWORT_DEBUG_FORCE_UNGLUED`),
  so this is fine today. A comment, or saving the allowance in
  `Budget::start`, would keep it so.
- There is no drop guard: a panic inside `f` leaves the allowance set.
  `Budget::limited` behaves the same, and panics end the check.

## 4. Is 2 G words sensible?

`number_words` charges a multiplication its schoolbook bound, (words of
m) × (words of n), and anything else the sum of its operands' words. With
2 G words, one multiplication stops at operands of about 45 K words (2.9 M
bits, about 860 K decimal digits). num-bigint multiplies numbers of that
size with Toom-3, in tens of milliseconds, which matches the lane's
measurement (0.9 G words in 50 ms a read). The lane's comparison with a
2 M-word cap, which cut 27 K-digit reads, was a good test of the
alternative.

The worst case is different: many medium operations. Numbers just past
num-bigint's Karatsuba threshold multiply in near-schoolbook time, and
additions really cost their word count. So a read could take about 1 to
2 s of real work before either cap stops it (for example, about 2 M
additions of 1 K-word numbers fit within both caps). That is still far
below the 20 to 50 s this ticket fixes, and below the step cap's own
worst case. **Sensible as it stands.** A cap of a few hundred M would
lower that worst case without cutting any read the lane measured. That is
an option to consider if a slow case turns up, not a change needed now.

## Probes and tests run

The probe files are in the review's scratch folder, not committed. Main's
binary is `target/release/stitchwort` from 10:34, after the SW-7434 merge.
The branch's binary is the worktree's release build from 11:15. Both were
run with `STITCHWORT_JOBS=2 nice -n 19`.

| Probe | main | branch |
|---|---|---|
| `h: x = tower 5 3 % 7` + `arithmetic` | checks, 2 s | checks, 2 s |
| `h: x = tower 6 3 % 7` + `arithmetic` | checks, 8 s | checks, 9 s |
| `g (x: T (tower 6 3 % 7))`, `doc` | no equations (performs abilities), 52 s | `g.eq1`, `g.eq2` generated, 37 s |
| `h (k): T (tower 6 3 % 7)`, `doc` | no equations (performs abilities), 18 s | `h.eq1 = (n => Done n)`, 33 s |
| the same with `tower 1 3` | no equations | no equations |
| `T (spin 1000 3000)` (3 M steps) | E-RESOURCE depth | (not run) |

Unit tests, `nextest --release -p stitchwort-core --lib -E
'package(stitchwort-core) & test(/a_part_/)'`: both pass. The new test
fails without the fix.

## Follow-ups

1. `performs_abilities` should give up rather than say "no abilities" when
   the read falls back and a sort-valued call remains (the medium finding;
   Sonnet, about 20 min, with the `h`/`g` probes as tests). The same check
   should be repeated for any other caller that looks for a head only an
   unfolding shows.
2. Optional: save and restore the word allowance in `Budget::start`, or
   document why it isn't needed (low).
