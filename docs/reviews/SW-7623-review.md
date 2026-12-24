# Second reading of SW-7623: a solution's read-back kept and used again

24 Dec 2026, Opus. The change is `08e0b875b1...93f879b06f`, `crates/` only.
The findings were made from the code and from runs before reading the commit
messages or the performance log.

## Verdict

**Merge.** I found no way for a kept solution to be read where working it out
again gives another term. In a build that did both at every kept read,
119,375 reads were compared, names, marks and locations included, and all
were the same. The library files' check cache entries were also byte-identical
with keeping switched off.

One gap is worth closing soon (finding 1): the conditions that say *when* a
read-back may be kept have no unit test, and three of the five can be removed
with nothing noticing.

## Findings, by weight

### 1. Three of the five conditions for keeping can be removed unnoticed (run)

I put a switch on each condition and ran `unify::tests::` (54 tests), then 22
programs, with that one condition off.

| Condition removed | Place | Unit tests | 22 programs |
|---|---|---|---|
| same number of arguments | `metas.rs:397` | pass | no change |
| arguments distinct, outermost first | `zonk.rs:399` | pass | no change |
| gluing on | `zonk.rs:433` | pass | no change |
| mentions no variable | `zonk.rs:456` | pass | 4 reads differ, 2 programs refused |
| mentions no unknown | `zonk.rs:455` | pass | 120 reads differ, 4 programs refused |

All five are needed, by reading:

- **Number of arguments:** `?m x` solved by `x => y => Nat` reads back as
  `y => Nat`, and `?m x y` as `Nat`. Both mention no variable in scope.
- **Distinct arguments:** at `?m x x` a cast between `x` and `x` can go away
  (rule K) and leave a term with no variable, where at `?m x y` it is stuck.
- **Gluing:** without it a solution is read back unfolded.

Proposed: a test beside `a_kept_solution_is_not_read_after_it_changes` in
`unify/tests.rs`, with `?m := x => y => Type 1` read at one argument and then
at two; a solution that mentions its variable read at two levels; one read
with gluing on and then off; and one whose inner unknown is solved between
two reads. The distinct-argument case needs a cast and could be asked of
`as_made` directly.

### 2. The scan test catches the usual spelling, not the ways around it (read only)

`definitions_are_opened_only_through_the_metavariable_store`
(`scan_tests.rs:671`) looks for `.transparent.set(`, `.insert(` and
`.forget_from(`. It misses:

- a name for the field: `let open = &g.machine.transparent; open.set(…)`.
  `MetaStore`'s own methods do this, and `metas.rs` passes without being
  excluded, which shows the hole;
- `Transparency::set(&g.machine.transparent, …)`, or a `.clone()` first;
- `crates/lsp`, which isn't scanned (it doesn't use the field today).

The three places that change the set today all go through the methods. So the
commit message's "a scan refuses any other" says too much. Two ways to fix it:

- **Smaller:** refuse any `.transparent` in elab outside `metas.rs` that isn't
  the first argument of one of the three methods.
- **Sturdier:** keep the set (an `Rc`) in the `closed_solutions` entry and
  compare it in `closed_solution`, as `value::Kept::fits` does for a kept
  unfolding. Then a missed place can't give a wrong read, and the scan is
  only a reminder. It touches `metas.rs:151` and `394-404` and the two calls
  in `zonk_solved`.

### 3. A transparent helper gaining its body doesn't raise the epoch (read, not reproduced)

`lift.rs:2280` declares a lifted helper, reads the drafts' solutions, and only
then defines it. `opaque_helper_admitted` raises the epoch for an opaque
helper alone. A closed solution that applies such a helper's result to a
further argument (`go 2 5`, where `go` returns a function) reads as that call
before the definition and may read as its unfolding after.

- 16,030 of the compared reads were in a store where a definition had gained
  its body since the solution was kept, and none differed.
- `p2.sw`, written to provoke it, didn't.
- The two forms are convertible, so the worst case is another spelling of the
  same term (a hash or a message), never something wrongly accepted.

If certainty is wanted: `self.attempt.store.metas_taken_back()` after that
`define_group`. I would not hold the merge for it.

### 4. A kept read costs no evaluation steps (read only)

This is the change's purpose, but it has an effect. Zonks also run inside
searches with their own limits (`auto`, `row_joins`, `assume`), so an attempt
that ran out may now finish, and could then be chosen over a later one. What
is accepted can only grow through this, unless the newly finished attempt is
a worse choice.

It is deterministic: the table is emptied with the declaration's unknowns, so
the same source takes the same steps under any number of workers. The size
limit is unaffected, as it applies to each read-back separately. No output or
cache entry in the sample changed. The rolling check's hash snapshots are the
wider test.

### 5. Memory: bounded by the declaration (read only)

There is one entry per unknown, dropped by `clear_metas`. Entries from an old
epoch stay until then or until overwritten. A term that used to be dropped
after a trial read now lives to the end of the declaration. Nothing builds up
over a session. `restore` could clear the table where it raises the epoch,
which is one line.

### 6. Comments (read only)

- `metas.rs:145-151`: the reason given for the epoch is only "a solution taken
  back since". It should add "or seen other bodies" (`open_only` says so), and
  that entries are made only with gluing on.
- `as_made` says *what* it accepts, not why the order and distinctness matter.
  One sentence would do: a repeated variable can make a stuck cast compute.
- `meta_epoch`'s doc still says it counts solutions taken back; it also counts
  changes of what is open.

Otherwise the code reads clearly.

## What a fresh read-back depends on, and what covers it

| It depends on | Covered by |
|---|---|
| the unknown's solution, and those it goes through | undo (`undo_since`, `restore`), `take_back` and `clear_metas` raise the epoch; `solve_meta` clears the table when it replaces one. No other code writes `solution` |
| an unknown not solved yet | a term with any unknown, the elided placeholder included, isn't kept |
| the unknown's number, used again | numbers are dropped by `restore`, `clear_metas` and search's `Restore`. A solved one has a trail entry, so the epoch moves |
| which variables it is applied to, and the level | the term mentions none (`free_levels` counts `Var`, `Case` and `NumCase` under binders); arguments distinct and in order |
| how many arguments | compared |
| `let`s around it | they enter only through `refold`, which a kept read still runs with its own level and `lets`; the evaluation gives every variable unmarked, never a `let`'s value |
| which opaque definitions are open | `open_only` (both ends, on early return and unwinding too), `open_also`, `forget_opened_from`. Core's own changes put the set back before returning |
| a definition's body, declared before defined | not covered for a transparent helper: finding 3 |
| forgotten definitions whose numbers are reused | `rewind_globals` clears the unknowns. A refused cache replay forgets only what nothing refers to yet |
| gluing | nothing is kept or read without it |
| erasure, program running, kernel mode | not in the key, and not needed: no kept read happened in any (0 of 119,375) |
| `keep` | matters only for a term with an unknown |
| source locations | evaluation drops them; only `Loc`s around the unknown and its arguments are looked through |
| binder names, proof marks | in the solution's closures, the same each time; compared exactly |
| steps, stack, deadline | finding 4 |
| what a fresh read leaves behind | unfoldings kept in the value's calls, which are only a saving; it solves and postpones nothing |

Also checked by reading:

- **RefCell:** `closed_solution` holds its borrow only to clone a term, and
  dropping a `Term` never reaches the store. No reentrant borrow.
- **Guard:** `Opened` puts the set back, then raises the epoch, the order the
  hand-written code had.
- **Old epochs:** `performs_memo`, `auto`, `lift`, `calls`, `run`, `meta_mark`
  and `Kept` compare for equality only, so an extra raise just makes them work
  again.
- **Store swaps:** no code clones or swaps a `MetaStore`; each worker has its
  own elaborator. So the guard's `Rc` is always the live store's epoch.

## The comparison

A temporary build, not committed, worked every kept read out afresh and
compared the two terms' full `Debug` text.

| Sample | Kept | Read again | Differ | Fresh one failed |
|---|---|---|---|---|
| 95 examples (`handle`, `opaque`, `unfolding`, `abstract`, `match`; 25 rejects) | 63,839 | 62,088 | 0 | 0 |
| 26 std files, `check --std`, fresh cache | 45,526 | 39,014 | 0 | 0 |
| `grow.py 5 8 1`, `grow.py 7 12 2 4`, five probes | 15,864 | 18,273 | 0 | 0 |

Of the 119,375 read again:

- 57,119 were at another level than when kept;
- 37,256 had more solved since;
- 34,846 were inside `let`s;
- 16,030 were after a definition gained its body;
- 5,462 were with an opaque definition open, all of them in my probes: no
  example or std file sampled had one.

**It can see a fault:** with the variable check off it reported 4 differences,
and with the unknown check off 120.

**Keeping switched off** (the same build):

- The output of all 95 examples and of 25 std files was identical in both
  modes. `Sql/TimesTests.sw` ran out of time at 100 s in both.
  `sql-keeps.sw` and `sql-service.sw` did too at first, and were run again
  with longer: 40,445 more kept reads compared, none different (not in the
  table, as part of them is).
- All 116 check cache entries the example runs had in common, and all 95 from
  the std runs, were byte-identical but for the random salt and the seal.
  These are library files' entries, as elaborated in each mode. The examples'
  own terms aren't in them, so for those the evidence is the read-by-read
  comparison and the output.

## The tests

- **Invalidation:** both new unit tests can fail for the reasons they name.
  Ignoring the epoch fails both. Not clearing on replacement fails the first.
  Removing any one of the four raises (`open_only`'s start and end,
  `open_also`, `forget_opened_from`) fails the second.
- **The unit tests are the only guard there.** In the 22 programs, ignoring
  the epoch added 87 kept reads and none differed; skipping the clear or the
  raise at `open_only`'s start changed nothing.
- **`rows_under_nested_handlers_are_read_back_once`** counts work, not time,
  and its "before" figures are well over its limits. I didn't run it.

## The author's argument

The explanation of the cost and of the change agrees with the code. Three
points:

- The performance log says a solution is kept "until any solution is taken
  back, or an opaque definition is opened or sealed". It leaves out "or
  replaced", which needs the separate clear. The commit message has it.
- "The terms are the same: the IR and JavaScript compared were identical" is
  weak evidence. Rows and types are erased from both, and they are most of
  what is kept. The cache entries above are the better evidence.
- "A scan refuses any other" is too strong (finding 2).

## Not looked at

- The timings in the performance log, and any timing.
- The language server in use: read only (it rewinds through
  `Attempt::rewind`, which clears the store).
- AoC, the roguelike, whole std, the hash snapshots, and most of
  `Sql/TimesTests.sw`, which ran out of time.
- `grow.py` at the sizes the log quotes.
