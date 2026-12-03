# SW-5661: review of "conv reads a solved unknown as its solution"

3 Dec 2026. Review of `lane/SW-5661` at d7a045edc against `main` at
394d400d1 (option A of `docs/reviews/SW-5640-conv-solved-unknowns.md`).
Code read, the tests below run, and about 35 probe goals checked with both
release binaries. The worktree was not changed.

## Verdict: merge

No fixes are required. Two optional wording fixes and two findings for
tickets are at the end; neither finding is caused by this branch.

| Question | Answer | Confidence |
|---|---|---|
| 1. Can the kernel's behaviour change? | No. The new branch needs a solution, and no evaluator the kernel can build has one. | high |
| 2. Is it sound for the elaborator? | Yes. It replaces a value by an equal one; the memo argument holds. | high |
| 3. What did `same_atom` lose? | In theory, a stuck call that now computes, inside an atom whose read-back has no unknown left. I could not make a goal that passes on `main` and fails on the branch. | medium: an absence, from probes |

## 1. The kernel

The new step in `conv_step` (`crates/core/src/value.rs`, top of the
function) runs only if `solved_unknown` is true, which needs
`g.meta_solution(m)` to return `Some`. Two separate barriers stop that in
the kernel; either is enough.

**Barrier 1: the kernel's store has no solutions.** This is the one the
argument rests on.

- `Ev` (`ev.rs`) carries `metas: &dyn Metas`. Outside tests, exactly two
  places build one: `Ev::kernel` (`ev.rs:165`, `metas: &NoMetas`) and the
  elaborator's (`crates/elab/src/lib.rs:1312`, its own store). I searched
  every `Ev {` and `metas:` in `crates/`.
- `Kernel::ev()` (`globals.rs:883`) is `Ev::kernel`. `Kernel` has no meta
  store, so nothing in `crates/core` can make any other `Ev` from one.
- Every function that adds to the environment takes `&mut Kernel` and runs
  in `in_kernel_modes` (`define_def`, `define_group`, `declare_def`,
  `assume`, `retype_def`, `set_run_body`, the `declare_data*` and
  `define_ctors` family, `add_validator`, `add_field_validator`, the pins
  in `pins.rs`, `native.rs`, `nat_add.rs`, `float.rs`, `partial.rs`,
  `registry.rs`). Each gets its evaluator from `g.ev()`. The inner helpers
  that take `&Ev` (`infer`, `check`, `check_type`, `infer_closed`) are
  handed that same one. An `&Ev` holds `&Env`, so a caller with the
  elaborator's `Ev` can ask those helpers a question (the typing oracle,
  outside the trusted base, as `ev.rs`'s module doc says) but can't admit
  anything through them.
- `NoMetas::solution` returns `None` for every `m`. So even a
  `Value::Neutral(Head::Meta(_), _)` that somehow reached the kernel's
  `conv` would not be touched by the new step.

**Barrier 2: the kernel refuses `Term::Meta`.** `check.rs:523`, in `infer`:
"unsolved metavariable". I did not trace that every subterm of every
admitted term goes through `infer` (trusted admission from the check cache
does not check at all), which is why barrier 1 is the one to rely on.

**The memos.** Three, none of which can carry an elaborator answer into
the kernel:

- `CallMemo`: a local of each outermost `conv` (`value.rs:5677`; one more
  at `value.rs:658`). Dropped on return.
- The tree memo (`TREE_MEMO`): a thread-local shared by kernel and
  elaborator, but its key includes the store's epoch (0 for `NoMetas`, from
  1 for the elaborator's store), and it is emptied when the outermost tree
  comparison ends (`impl Drop for TreeMemo`).
- `EvalCaches` (hashes, erasure, proof positions, reliance): none holds a
  conversion answer.

**The check cache.** It replays declarations the kernel accepted, trusted
on load (`elab/src/cache/core_entry.rs`, `kernel::admit_trusted_*`). The
kernel accepts what it did before, so no entry becomes wrong; and
`docs/core.md` line 57 says every key carries the build's source
fingerprint, so entries written by `main`'s binary are misses for the
branch's anyway.

**The reference evaluator** (`reference.rs` `conv_in`): the same test with
the same `g.meta_solution`, so inert under `NoMetas` for the same reason.

**Cost in the kernel:** one tag test per pair at `Stage::Calls`; the store
is asked only when the head is `Head::Meta`. I did not measure it.

## 2. The elaborator

**The step is sound.** `force_solved` replaces `?m args` by `m`'s solution
applied to `args`: the value everything else already takes it to be
(`force`, evaluation of `Term::Meta` at `value.rs:2379`). The rest of
`conv_step` then runs on a pair equal to the one it was given, under the
solutions made. So a new "yes" is a true "yes" under those solutions, and
no "yes" becomes "no". `conv`'s two preconditions (one type, the level)
are untouched.

**It reaches inner parts.** Every `ConvTask::Values` starts at
`Stage::Calls` (`conv_with`, `value.rs:5760`), and spines, fields, eta and
case-tree scrutinees all go through tasks or `conv_with`. Where some rule
looks at a part directly instead, the worst case is the old "no".

**"Nothing is solved during one outermost `conv`" holds by construction.**
`crates/core` sees the store only through `Metas`, which has `solution`
and `epoch` and nothing that writes. `conv_with` passes itself as the
comparison closure, never the unifier.

**"A remembered 'different' doesn't outlive it" holds.**

- `CallMemo::Different`: the memo is the outermost `conv`'s local.
- Tree memo: `record(false)` needs `settled`, which for `Relation::Conv`
  is `settled && m.unifying == 0` (`TreeMemo::enter`), so a `conv` nested
  in a unification never records a "different". Everything is dropped when
  the count of open comparisons reaches 0.
- A remembered "equal" can outlive solutions being added inside an
  enclosing unification. That is right: equality survives more solutions,
  and taking one back changes the epoch in the key.

The change adds no new kind of dependence on the store: `conv` already
read solutions through `force` and evaluation, so these memos already had
to be right for that.

**Elaborator judgements the kernel doesn't repeat** (the audit's list:
`time.rs:937`, `interfaces.rs:705` and `777`, `partial.rs`, `shared.rs`,
`lib.rs:3155`, `abstract_types.rs:733`) compare values evaluated on the
spot from finished terms, with no stale unknown in them, so the step
doesn't fire there.

## 3. What `same_atom` lost

**Old:** `conv`; on "no", if the two read-backs had the same head and
argument count (`same_shape`), evaluate both read-backs and `conv` again.
**New:** one `conv`.

The second pass covered two things. Cause A (a solved unknown inside a
value) is now in `conv`. Cause B (a call stuck on an unknown that computes
now that the unknown is solved) is not: by the code, `conv` of
`Neutral(Def pick, [?c, k])` against `k` ends in `push_eta` and says
"different".

**Why I found no regression.** What still covers cause B:

- **`arithmetic`** (`omega.rs` `Quoter::atom`): after `same_atom`, a third
  loop unifies the new atom with each earlier one of the same shape when
  either read-back mentions an unknown. An atom kept from before a solve
  made during the run has the unknown in its kept read-back, so this loop
  takes it, with a larger budget (1,000,000 steps against 20,000), and
  unification recomputes stuck calls.
- **Incoming values** headed by a definition are recomputed first
  (`recomputed`, `omega.rs:2403`, `2506`).
- **Facts and goals arrived fresh** in every probe: the notes of a failing
  `arithmetic` printed `u k`, not `u (pick ?c k)`, for a hypothesis, a
  `let` and a listed fact whose types I had arranged to be made before the
  solve. Evaluation of a `match` forces its scrutinee, so the audit's
  "stale environment" route gives cause A only.

**The theoretical loss that remains.** An earlier atom whose *value* holds
a stuck call on an unknown already solved when the atom was stored, so its
read-back has the solution written in and no unknown. Then `arithmetic`'s
unify loop is skipped (no unknown in either read-back), and `algebra`
(`ring.rs` `Reader::atom`) has no such loop at all. I tried to reach it
and could not; I can't show it is unreachable.

**Probes** (each checked with both binaries, `--no-cache`; same result on
both in every case). Files are in the scratch folder, `probe-batch1.sw` to
`probe-batch7.sw`.

| Batch | Shape | Goals | Result on both |
|---|---|---|---|
| 1 | `arithmetic [lem _, lem2 …]`: atom `u (F ?n)` kept, `?n` solved by a later atom, then `u (F 6)` computed. `F`: recursive def, numeral match, `*`, `/`, `%`, `-`, `if`, list length, record field, a lambda, a list | 12 | 11 pass; `sameHead` fails (finding 2) |
| 2, 6, 7 | hypothesis or goal whose type holds `pick c k` with `c` an unknown solved by an earlier or later argument; `arithmetic`, `algebra`, `byFacts`, `cases` | 14 | all pass (2 more fail on both because the tactic runs before the solve) |
| 3, 4 | a `let`-bound fact made stale, then listed | 3 | pass, or fail the same way where I made the goal false to read the atoms |
| 5 | unknown solved as a stuck call (`Q r c` trick), then listed | 2 | same |
| 1 (variant) | the same with the fresh atom from a hypothesis read first | 1 | fails on both (finding 1) |

**Repo proofs:** `check --no-cache` of Aoc.Year2026.Day02.Proofs (46 uses
of `arithmetic`) and Aoc.Year2020.Day09.Proofs passes with both binaries.

## Tests run

All in the worktree, `--release`, 2 threads, `nice -n 19`.

| Test | Result |
|---|---|
| `-E 'package(stitchwort-cli) & binary(running) & test(/examples::soundness/)'` | 1 passed (4.4 s) |
| `-E 'package(stitchwort-driver) & test(=hash_stability::projects)'` | 1 passed (35 s) |
| `-E 'package(stitchwort-core) & test(/conv_reads_a_solved_metavariable\|…/)'` | 1 passed (the lane's unit test; the two other names in my filter matched nothing) |
| `check --no-cache Aoc.Year2026.Day02.Proofs Aoc.Year2020.Day09.Proofs`, branch binary | checked 6 namespaces, 14 s |
| the same, `main`'s binary | checked 6 namespaces, 17 s |
| `check --no-cache examples/accept/conv-solved-unknown.sw` | branch: checked; `main`: 8 errors (4 `E-FACTS`, 4 `E-CASES`), so the test fails without the fix |
| `check --no-cache` of `arithmetic-eta-atom.sw`, `cases-solved-unknown.sw` | checked, both binaries |

Not run: the examples suite, `hash_stability` for the prelude and
examples, the differential tests against the reference evaluator, the
benchmark.

## Optional fixes

1. `docs/core.md`, the new paragraph's last sentence: a stuck `case` "is
   recomputed only by the elaborator's `Ctx::conv_now`". Unification and
   `omega.rs` `recomputed` do it too; "not by conversion" would be exact.
2. `omega.rs`, `same_atom`'s doc: worth a clause that a stuck call inside
   an atom is left to the unify loop in `Quoter::atom`, and that
   `Reader::atom` in `ring.rs` has none.

## Findings for tickets (both on `main` too)

1. **`arithmetic` doesn't merge an atom made stale during its own run with
   a fresh one read earlier.** With a hypothesis `h2: 7 ≤ u k` read first
   and then `lem _` giving `u (pick ?c k) ≤ w ?c`, `?c` is solved as
   `True` by `w True` afterwards, and nothing compares the two atoms
   again. The error lists "atoms: `w True`, `u k`, `u k`" and "`u k` and
   `u k` differ only in `k` and `pick _c k`", which reads as nonsense.
   Listing `lem True` passes. Repro: `probe-finding1.sw` in the scratch folder.
2. **A kept atom isn't computed once its unknown is solved.** In
   `sameHead` (`probe-batch1.sw`), `lem _` gives `tri (half ?n) ≤ w ?n`;
   after `?n := 6` the atom is shown as `tri 5` but stays an atom, while
   the second fact `7 ≤ tri 5 + 5` is computed away to `0 ≤ 0`, so the
   goal `2 ≤ w 6` isn't proved.

## Working friction

- **Namespace names for the AoC check.** The brief named
  `Aoc.Year2026.Day02.Proofs`; I saw a `Proofs/` folder of five files and
  passed `…Proofs.Cost` and so on, which is `E-NAMESPACE-UNKNOWN` (the
  files all declare `…Proofs`). The error says exactly what to name
  instead. Cost: one wasted background run, about 2 min. The brief was
  right; I should have used it as given.
- **Finding out whether a value is stale.** Most of the time on question 3
  went on arranging a stale hypothesis and then not knowing whether the
  tactic saw it stale or fresh; the only window was the "facts" and
  "atoms" notes of a deliberately failing goal. About 10 min. A debug
  switch that prints an atom's kept value beside its read-back would have
  settled it in one run.
- **Successor patterns.** The crib in `docs/syntax.md` doesn't say that a
  clause pattern is `Succ n`, not `n + 1` (`E-PARSE`); one line there
  would have saved a round trip. `test` as a theorem name is refused as a
  keyword, also one round trip.
