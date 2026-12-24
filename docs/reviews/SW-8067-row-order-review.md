# SW-8067 review: abilities that only stop sort first in a row

Reviewed: `lane/SW-8067` up to beacbb385f (`crates/elab/src/lib.rs`,
`effects.rs`, `cache/`, three examples, the note
`docs/proposals/row-order-control-first.md`). Independent of its author,
24 Dec 2026.

**Verdict: merge, after two small documentation edits (findings 2 and 3).**
The key is computed once from the kernel's record, stored, and read in the
three places that sort; I found no way for two readers to disagree, no
program whose behaviour changes on any of the four runners, and the cache
follows every edit I tried. One thing is not the code's: the note says its
two decisions were the orchestrator's, and what a user sees in goals, hover
and messages changes (finding 1).

Compilers: the lane's release build, rebuilt from beacbb385f for this
review, against `ver-batch42`. For the trial project the baseline read the
lane's library, which differs from batch 42's in comments only (main's
library has moved on to batch 44 and no longer fits the trial).

## Findings, by cost to a user

### 1. What a reader sees changes, on the orchestrator's call

Rows print in the kept order, so `{IO, Fail}` is shown as `{Fail, IO}`,
`{State Nat, Fail}` as `{Fail, State Nat}`, and a user's own stopping
ability jumps ahead of the library's resumable ones in every goal, hover
and message. The note's "Decisions" says both calls were the orchestrator's.
User-visible language is Matt's by `CLAUDE.md`; this wants a D question
(recommendation: yes, the rule is the right one), before or with the merge.

### 2. The kernel spec states another order

`docs/core.md`, "Rows": "Abilities are sorted by where they're declared in
the source (whatever order they were checked in)." That was already not what
the compiler did (the library's first, then by name), and this lane changes
the order again without touching it. Suggested: "Abilities are kept in one
order, the elaborator's (`effects::RowOrder`): those none of whose operations
can be resumed first, then the library's, then by full name; the kernel
compares rows as lists and knows no order."

### 3. A doc comment has changed owner

In `crates/elab/src/lib.rs` the new `some_operation_resumes` was put between
`fn ability` and its doc comment, so "`ability A params where op : X -> {A
params} Y …`, as three generated declarations …" now opens the doc of
`some_operation_resumes`, and `fn ability` has none. Move those four lines
back down to sit directly above `fn ability`.

### 4. Small

- `Ok(ops == 0)` can't be reached: `ability None0 where` with no operations
  is `E-PARSE`. Harmless; the comment "(an ability with no operations counts
  as resuming)" describes a case that can't be written.
- The measure file is written against the trial as of batch 42; main's
  trial has since changed (batch 44, columns are fields), so
  `rules-by-handler-lemmas.sw.txt` will want the same edits when it is next
  used.
- Hash snapshots are not recorded on the branch (said in the note); the
  lane is two batches behind main.

## The six questions

1. **Two readers, two orders?** No, as far as I could push it.
   - One definition of the key (`AbilityInfo::order`), read by the three
     sorts in `effects.rs` and nowhere else; no other code sorts or compares
     abilities for a row (grep over `crates/`: the remaining `.order` reads
     are two messages on `path`, the cache codec, the cache dump and the
     smart cache's answer).
   - It is computed in the declaring namespace and stored, so a namespace
     that sees less reads the stored answer. An ability's own operations
     can't name another ability (`E-ABILITY`: "performs just `Other`"), so no
     row is read before the key exists. A use written above the declaration
     gets the same order as one below (`{Alpha, Zed}` with `Zed` stopping
     prints `{Zed, Alpha}` in both places).
   - A parametrised ability has one place: the parameters are variables when
     the result is read.
   - Cache: `FORMAT` 59 → 60 and `SHADOW_FORMAT` 14 → 15; the format is in
     every key and in the entry's header, so entries of the old order are
     misses, carried-over ones too. Editing by hand, three namespaces
     (`C.Never`, `C.Nothing`; `A` with `Quit: () → Never`, `Halt: () →
     Nothing`, `Log`; `B` with rows over the three): (a) `def Never: Type :=
     Empty` to `:= Nat`, (b) `type Nothing: Type` to `type Nothing = | One`,
     (c) `Never` back to `Empty`. After each, a cached check elaborated `A`
     and `B` again and `check --verify-cache` (a fresh elaboration compared
     with the cache, terms and all) reported no stale entry (`agree=8
     differ=0`, `def_stale=0`); the row then printed `{Quit, Halt, Log}`, as
     it should with `Halt` resumable. The lane's own test
     `an_ability_read_from_the_cache_sorts_where_it_did` passes.
   - Not tested: the editor's live session. By reading, it re-elaborates
     from the edited declaration on, and other namespaces through the same
     cache keys.
2. **Computed safely?** Yes. The result must be in `Type`: `False` (the
   proposition), `0 = 1` and a type computed by `if` are refused at the
   declaration (`E-UNIVERSE`), so nothing in `Prop` reaches the rule. Read
   off printed rows: a result that computes to `Empty` without the argument
   (`loop 3`, `pickT Empty True`) counts; one stuck on the operation's
   argument (`pickT Nat b`, `loop n`) or on a parameter (`pickT t b`, `t`)
   doesn't; `Fin 0` doesn't; a pair argument (`(Nat, Text) → {P} Empty`)
   counts; two arguments are refused before the rule (`E-ABILITY`). A result
   that doesn't finish computing is the evaluator's resource error, at the
   declaration, as for any type. `Odd (t)` stays put, which is right (one
   place whatever the arguments), and it is said: in the function's doc, the
   note and the reject example; `docs/syntax.md` says "returns a type with no
   constructors" and the `opaque` exception but not the parameter case, which
   could take half a sentence.
3. **Another order contradicted?** Only `docs/core.md` (finding 2). The
   runners don't number abilities by row position: the four agree with each
   other and with the baseline (question 4). `rows_out_of_order` (SW-7986)
   sorts by the same key. `MOVES_NOTE` ("one written out is sorted, and `{A |
   e}` keeps `A` first") is still true. The formatter doesn't sort rows. Of
   the snapshots holding a row with a resumable library ability before
   `Fail`, `Throw` or `Abort`, none prints a kept row except the lane's own
   (`main_must_have_the_right_type` uses its own `Abort` that returns `()`).
   Goal-index and hover snapshots with such rows will move with the hashes;
   I didn't run them.
4. **Meaning.** Unchanged. One program, both compilers, `--reference`,
   `--machine`, `--js`, `--native`: all eight outputs identical. `Fail`
   outside `State` gives `Err boom` (the state is lost), inside gives `(5,
   Err boom)`. A second program with `main` in `{IO, Fail}` (kept as `[Fail,
   IO]` now) that prints, then fails: identical on all eight, `error: two is
   bad` after the lines printed.
5. **Handlers.** In the same program: a user's stopping `Quit` handled
   outermost and innermost of `State`, `Mixed` and `Log` (`Err three` against
   `(3, Some (41, Err three))`); `Mixed`, with a stopping and a resumable
   operation, resumed and stopped (`Ok (41, None)` against `(4, None)`) and
   kept after `State` in the printed row; `Abort` in the tail of `{Throw
   Text, Fail, State Nat, Abort}`, each of the four ways out taken; a
   function over `{State Nat | e}` called with `e` solved to the stopping
   abilities (`(9, Ok 9)`, `(9, None)`). All as the handlers' nesting says,
   on every runner, same as the baseline.
6. **The measure.** `rules-by-handler-lemmas.sw.txt` against the trial's
   `Rules.sw`: everything before `Library.Step`, `Library.Step` itself, the
   statement of `respondSteps`, and everything after it are identical
   (diffed). `respondSteps` is still `∀ library way today request`, about the
   trial's own `respond` (`Service.sw`, untouched). New are three lemmas,
   each `∀ library way today request` and the route's argument, about the
   trial's own handlers; the proof is `Http.Routes.everyRespond` with one
   lemma per writing route. In a copy of the trial: the lane checks it; the
   baseline refuses it at the first route (`E-TYPE-MISMATCH` at
   `registerSteps …`, 1 error); the trial's own `Rules.sw` still checks under
   the lane.

## What was run

Probes `e1`–`e5`, `m1`, `m2` and the three-namespace project, in
`/private/tmp/claude-550/s/318779087158/scratchpad/lane-8067-review/`. Tests,
from the lane's test binaries (built minutes before the last commit's
rename): `check_cache::digest::an_ability_read_from_the_cache_sorts_where_it_did`,
`…::an_edited_ability_below_checks_what_uses_it_again`, and the accepted and
rejected example tests filtered to the lane's three examples: all pass.
`docs/guide/examples/counting-rule.sw` checks. Not run: any suite, the hash
snapshots, the library, the editor tests, clippy.
