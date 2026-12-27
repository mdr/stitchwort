# Review of SW-8755: a stuck unfolding is made again once something is solved

Reviewed: branch `lane/SW-8755` at f12c163ee6, commits a4d6f980b2 (kernel
evaluator), be09a8cfef (fallbacks), f12c163ee6 (hashes). Old compiler for
comparison: batch 86. Probes are in [SW-8755-probes/](SW-8755-probes/).

## Verdict

**Merge a4d6f980b2 (and its hashes). Don't merge be09a8cfef as it is.**

- The kernel change is sound: it only adds a condition under which a kept
  unfolding is thrown away, and for the kernel that condition never fires.
  It fixes more than the lane's example (four more shapes below), and I found
  no program whose steps blow up.
- The fallback commit refuses a valid program that batch 86 accepts: the
  mirror image of its own example
  ([fallback-mirror-now-refused.sw.txt](SW-8755-probes/fallback-mirror-now-refused.sw.txt)).
  It moves the refusal from one order of evidence to the other. It needs a
  rule that doesn't depend on order (below) before it merges.

## 1. Can the kernel accept more, or find two different things equal?

No.

- `Kept::fits` (`crates/core/src/value.rs:381`) gains one conjunct,
  `stuck_at.is_none_or(|at| at == g.metas.solved())`. Every unfolding a
  reader may use now, it could use before. The only new behaviour is that an
  unfolding is computed again, by the same evaluator from the same call, which
  is what already happens at every change of epoch. No reader of a kept
  unfolding gets a value it couldn't have got before the change in some state.
- The kernel's `Ev` is built only by `Ev::kernel` (`ev.rs:172`) with
  `NoMetas`, whose `epoch` and `solved` are both 0. It reads only unfoldings of
  epoch 0. The only writers at epoch 0 are `NoMetas` and one test double
  (`tests/it/glue.rs` `Epoch`, `solved` 0); `MetaStore`'s epoch starts at 1
  and only grows (`metas.rs:224`, `:557`). So every unfolding the kernel can
  read has `stuck_at` `None` or `Some(0)`, and `fits` answers for the kernel
  exactly as before.
- Implementations of `Metas`: `NoMetas`, `MetaStore`, and seven test doubles
  (two in `value.rs` tests, five in `crates/core/tests/it`), all returning 0.
  None in the server, the CLI or the web build. `Kept` is private to
  `value.rs`: one writer (`Unfolding::set`, `:404`, called at `:3304`,
  `:3305`, `:3314`, `:4709`), one reader (`Unfolding::get`, through `fits`),
  two drops.
- Is a count comparable where two are compared? A count is compared only
  together with the epoch. In one store every change of a solution goes
  through `note_on_trail` (`metas.rs:459`; `solve_meta` and `take_back` are
  the only writers of `Meta::solution` besides the undos), which adds one, and
  every undo (`undo_since`, `restore`, `take_back`, `exchange`, `clear_metas`)
  moves the epoch. So within an epoch the solutions only grow and the count
  names them exactly; `exchange` keeps the counters, so
  `Attempt::without_unknowns` can't repeat one. An equal count by chance from
  another store would also need an equal epoch, and such an unfolding was
  already read before this change: the new condition can only refuse it.
- Across declarations `clear_metas` moves the epoch, so nothing the
  elaborator kept is read by the next declaration, as before. `Unfolding` is
  `Rc`/`RefCell`, so it doesn't cross threads, and it isn't written to the
  check cache.
- The unifier's records: pairs found different are filed under
  `solved_state` and `epoch_adds_nothing` (`run.rs`), pairs in `TreeMemo`
  under the epoch and only if settled. Under one key the solutions are the
  same, and a stuck unfolding read there was now computed with exactly those,
  so a record is filed more exactly than before, not less. I read this, I
  didn't test it beyond the lane's examples.

## 2. Is `may_compute_later` right?

What it covers (`value.rs:351`): a definition or quotient form at the head, or
any head with a cast on its spine, also under `Succ`s. That is every stuck
form an unfolding can have at its top apart from a variable's (which never
computes) and an unknown's (which `force` follows). A projection of a stuck
call, a stuck `match` and a native waiting for an argument all have the
definition at the head.

Tested, each five calls deep so that `stale` (three deep,
`calls.rs:381`) can't mend it. Refused by batch 86, accepted on the branch:

| Stuck form inside | Result |
|---|---|
| a constructor holding a stuck call (`unbox (box b)`, `box b = Some (one b)`) | accepted now |
| a lambda with a stuck call under it (`app (fn b)`) | accepted now |
| a field of a record built from a stuck call (`(pair (one b)).l`) | accepted now |
| a sum's base (`isTwo (dbl n + 0)`) | accepted now |

These work because with gluing each inner call is its own `Value::Call` with
its own `Kept`.

**Still refused, and reachable**: a native stuck on an unknown, as an
argument. `Std.Nat.leq 3 ?n` runs at once when it is evaluated and is a stuck
value, not a call, so it has no unfolding to make again; `force` doesn't look
at it. [native-argument-stays-stuck.sw.txt](SW-8755-probes/native-argument-stays-stuck.sw.txt):

```
theorem use ∀ (lem: ∀ (n: Nat) => whole (lastly (one (one (one (one (Std.Nat.leq 3 n)))))) n = (n, True)):
    whole (lastly True) 5 = (5, True) := lem _
```

is refused on both compilers with "`lastly (one (one (one (one (3 <= 5)))))`
here, but `True` is expected"; `lem 5` checks. This is the case the new
comment in `run.rs` calls "a value already taken out of one". It is a refusal
kept, not a regression; worth a ticket because the message shows a term that
plainly computes to `True`.

Not examined: a dictionary's method call (folded, never glued) stuck on an
unknown instance, and values made with gluing off; both are the same family
(a stuck value that isn't a call).

A note on `value.rs:4709`: `eta_fields` writes a field's unfolding as the
stuck call itself. It now has `stuck_at`, so after a solution the field is
computed through its base again. I saw no wrong result from it (the `proj`
probe passes), but it is a writer the lane's notes don't mention.

## 3. Kept too long, or made again too often?

Not kept too long: the count only grows, so an unfolding stuck at count `n`
is never read once anything more is solved, whatever is undone later (an undo
moves the epoch too).

Made again too often: the cost is one more unfolding per solution per stuck
call that is forced after it. The evaluator never solves anything, so there is
no loop inside a `force`. I looked for a blow-up with one stuck call that takes
about 5,500 steps to get stuck (`heavy 300 b`: 300 nested calls, then stuck on
`b`) shared by `n` places, with `n` unknowns solved one at a time around it.
Steps of the one theorem, `check --timings=all`:

| Shape | n | batch 86 | branch |
|---|---|---|---|
| list compared element by element ([steps-list-8.sw.txt](SW-8755-probes/steps-list-8.sw.txt)) | 4 | 40,791 | 62,499 |
| | 8 | 64,144 | 107,560 |
| | 16 | 111,181 | 198,013 |
| | 32 | 204,251 | 377,915 |
| arguments checked one by one ([steps-arguments-8.sw.txt](SW-8755-probes/steps-arguments-8.sw.txt)) | 4 | 201,569 | 201,481 |
| | 8 | 335,537 | 335,353 |
| | 16 | 603,433 | 603,057 |
| | 32 | 1,139,225 | 1,138,465 |

Both compilers are linear in `n`. The first shape costs the branch 1.85
times batch 86's steps (about 11,300 a unknown against 5,850): one more
unfolding of the stuck call per unknown. The second is unchanged, probably because the
failed tries of arguments already undo, and so already made every unfolding
anew. I found no shape worse than a factor of two, and none that isn't linear.
The lane's library figures (+0.4 % to +0.8 %) fit that.

## 4. The fallback commit

**It refuses a program batch 86 accepts.**
[fallback-mirror-now-refused.sw.txt](SW-8755-probes/fallback-mirror-now-refused.sw.txt)
is the lane's example with the last argument `7` instead of `True`:

```
theorem use: 1 = 1 := chain _ _ known 7
```

- batch 86: checked (`x` is `5`, from the try; `chain Nat 5 known 7` is valid).
- branch: `E-TYPE-MISMATCH`, "`True` builds a `Bool`, but the expected type is
  `Nat`".

The first conjunct gives `x` the fallback `True` outside a try, the second
gives `5` in a try, and which is right depends on what `a` turns out to be,
which neither comparison knows. "From a try never replaces one from outside"
picks by where a fallback was found, and that says nothing about whether it
fits. A fallback for `x` is found together with one for `a`, and is valid only
if `a` ends up the same.

Also, "outside a try" isn't "from a comparison that held": `restore` puts a
fallback back only if an unknown was made since the mark
(`metas.rs:650`), so one written in an attempt that is then undone can stay,
marked as not from a try, and now blocks every later one from a try. I didn't
build a program for this.

A rule that doesn't depend on order: keep both (or all) candidates and, where
a fallback is taken (`lib.rs:2516`), take the first whose type is the
unknown's type under the solutions there are then.

**Is a leaked fallback only a matter of taste?** No, the user should know.
[fallback-leak-fills-a-program-value.sw.txt](SW-8755-probes/fallback-leak-fills-a-program-value.sw.txt):

```
def chosen (a: Type) (x: a) (h: outer (ignores a x 3) 1 = True): a := x
def v: Nat := chosen _ _ known      -- known: outer (wrap 3) 2 = True
```

checks on both compilers with no warning, `v = 5` proves by computing, and
the program prints `v = 5`. The `5` is in the body of `wrap`; it was found
while comparing `outer`'s arguments, a comparison that failed. Nothing the
user wrote determines `x`. The kernel checks the term, so nothing false is
proved, but a `_` in a program is filled with a value from an unrelated
definition where "can't work out this argument" is the honest answer. This is
in batch 86 too, so it isn't this lane's regression. It needs a ticket, and
probably a decision of Matt's: whether a fallback may fill an unknown that
something other than the ignoring call reads.

## 5. docs/core.md

The new sentence (line 296) is right about the kernel and about when: "once
any unknown has been solved since". "An unfolding that is stuck" is vaguer than
the code: it should say which (a definition or quotient form at the head, or a
cast on the spine, also under `Succ`s), and that a stuck value inside an
unfolding that isn't itself a call (a native on an unknown) is not made again.
The cast paragraph (line 384) still holds. Nothing else in the file speaks of
when unfoldings are dropped.

## Not looked at

- The hash snapshots (f12c163ee6) and the five moved lines of `hash --std`:
  not rerun. That a lifted helper's type is now written computed
  (`Effect.Comp op res a`) I took from the commit message.
- The examples suite, the soundness set, the server's goal display.
- Whether an unknown under a `Succ` at the top of an unfolding (`Succ ?m`)
  is always forced by its readers; `may_compute_later` leaves it out, as
  before.
- Wall time: the machine was busy; all figures are steps.

## Tests run

`package(stitchwort-elab)`, by name:
`a_sum_is_read_through_an_unfolding_stuck_before_its_unknown_was_solved` and
`a_fallback_written_to_an_older_unknown_is_undone`: both pass.
