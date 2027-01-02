# How work gets done

Stitchwort is built by Matt with AI models doing most of the writing. This
note records who does what, so the split stays consistent between sessions
and any model working on the repo can read it. The kanban board in `board/` is the task list (see [board/README.md](../board/README.md)).

## Who does what

| Model | Used for |
|---|---|
| **Claude Opus** | Design notes, analysis, anything touching the kernel or soundness, proofs, tricky bugs, writing specs for other models, and reviewing every diff before it's merged (and, for changes that generate kernel terms or touch proofs, a dedicated review). Also orchestrates: hands out tasks, merges, runs the test tiers. |
| **Claude Sonnet** | Work near the kernel or proof generation, tasks where generality and design judgement matter, changes across several crates where a wrong guess would spread. |
| **DeepSeek V4.1 Flash** (via OpenCode Go) | The default for well-bounded tasks up to medium difficulty, from a goal-level brief: diagnostics, small features, elaborator changes with a clear goal and a repro, and mechanical work (renames, sweeps, boilerplate, new tests). |
| **GLM-5.3-Flash** (via OpenCode Go) | Fallback when DeepSeek is unavailable. |
| Local model (Ollama) | Offline fallback only; about 20 times slower. |

The aim is to spend Opus on the hard reasoning and hand everything else to
cheaper models. The split is provisional (D2208, 2 Nov 2026): it comes from
SW-1084, where DeepSeek and Sonnet got the same goal-level brief for an
easy, a medium and a hard task. DeepSeek's code matched Sonnet's at every
level; its failures were in process (a backgrounded build that ended its
one-shot run, a test it never ran), which three standing lines in its
brief now cover (`CLAUDE.md`, "Choosing the model"). Each closed task's
ticket records how the model did, and the split is looked at again after
about ten more.

## Significant designs

A design that changes the language goes in a note under `docs/proposals/`,
researched against how other languages do it. Matt decides the open
questions, an independent reviewer reads the note, and only then does
implementation start, usually in stages.

## Paper lanes

A paper lane reads code, docs and the web, and writes one document; it runs
no builds, tests, benchmarks or long commands, so it adds no load to the
machine (D3343). Design notes and code reviews are paper lanes. Their shared
rules are in [`dev/briefs/design.md`](../dev/briefs/design.md) and
[`dev/briefs/review.md`](../dev/briefs/review.md): a lane brief points at the
right one and adds the task, the time estimate and the D number range.
Change those files rather than retyping rules into briefs.

Paper lanes are how idle slots get filled: while a heavy job (the broad
tier, a long build) holds the machine, or whenever a slot would otherwise
wait, pick a design note, a review of recent merges, a literature survey or
a friction synthesis from the backlog (Matt, 6 Nov 2026: "we can do a lot
with analysis-only [lanes]: doing designs or code review or literature
review"). They run beside the build lanes, not in place of them: with spare
weekly capacity Matt asked for one or two Opus paper lanes to be kept going
alongside (7 Nov 2026). How many is a matter of the week's quota, so ask
when it's unclear.

## Build lanes

The shared rules of the lanes that change code, proofs or docs are in
[`dev/briefs/lane.md`](../dev/briefs/lane.md). It holds what lasts; what
changes from day to day is in the `STATE.md` that `task lane:ready` writes in
the lane's scratch folder ("A lane from start to end" below).

## Handing a task to DeepSeek

1. Make a scratch clone with no git remote, so the model can't push:
   `nix develop -c task scratch:new -- sw-N`, from the main checkout
   (`.claude/worktrees/scratch-sw-N`; see "Lane checkouts" below).
2. Run OpenCode there in the background with the brief (the command is in
   `CLAUDE.md`, "Choosing the model"). The brief gives the goal, a repro and
   the limits, and says: no sub-agents, no commits; never run a command in
   the background; run `cargo fmt`, clippy and the relevant targeted tests,
   and every test it adds, showing them passing; leave new snapshots
   (`.snap.new`) and benchmark changes for the reviewer; finish with a
   report of each command and its result.
   The brief also gives a time estimate; the run stops and reports at 1.5×
   it, and the orchestrator watches the elapsed time and stops a run at 2×
   that is going in circles (D2216; `CLAUDE.md`, "Choosing the model").
   Run it with `--print-logs`, so its log shows activity, and with stdin
   from `/dev/null`: given an open pipe as stdin, `opencode run` waits for
   it to close and never starts (SW-1097; upstream anomalyco/opencode#59287,
   open on 2.1.4 and 2.2.x). A run that still logs nothing past its server's
   start within 2 minutes has hung some other way: stop it, start it again,
   and record it on SW-1097 (D2217).
3. Opus reviews the diff line by line and reruns the tests it relies on.
   DeepSeek has introduced real bugs before, and once handed over a test it
   had never run, so its own "tests pass" isn't enough. Fixes from the
   review go to the same OpenCode session, which keeps the run's context
   (D2438, Matt, 5 Nov 2026): `opencode run --continue` (or `--session
   <id>`) with the same flags and `</dev/null`, the review comments as the
   message, in the same clone. OpenCode 2.1.4 also has `--fork` on `run`,
   but no `--attach`; messages to a run in progress (`opencode serve` and
   `POST /session/:id/prompt_async`) aren't reliable yet, so don't use them.
4. Commit in the clone with the ticket in the first line, `(SW-N)`, and the
   trailer "Done by OpenCode with DeepSeek V4.1 Flash (OpenCode Go) from a
   spec by Claude; reviewed by Claude", check the commit author, then fetch
   and merge into `main` (the merge message names the ticket too).
5. Regenerate snapshots and the benchmark baseline, stage them, and let the
   batch's check run (below). For playground changes also run `task test:browser`.
6. Update the ticket: move it to done and record the commits (`board/board commit N HASH`, `board/board move N done`).
7. Delete the clone (`rm -rf .claude/worktrees/scratch-sw-N`), only once
   the lane is merged: review fixes need its session.

Claude's own lanes work the same way, in git worktrees instead of scratch
clones.

## Pre-commit hook

Unformatted `.sw` and `.rs` files that reach `main` turn Overmind's rolling
check red (`fmt::the_repository_sources_are_formatted`), so `git commit`
checks the staged ones (D3681, SW-3952). The hooks are declared in
`flake.nix` with git-hooks.nix and run by prek. Checks at commit time are
format, type check and, for merges, `cargo check`; nothing else (no clippy, no
tests, and the hooks are not in `nix flake check`). prek stashes unstaged
changes for each commit and restores them after the hooks run: it saves them
as a patch under `~/.cache/prek/patches/`, cleans the working tree, runs the
hooks on what is staged, then re-applies the patch (and if a hook's own
changes conflict with them, reverts the hook's changes). Its messages say
"Unstaged changes detected. Temporarily saving them to ..." and "Restored
unstaged changes from ..."; this is read from prek 0.4.14's binary and its
patch folder here, not from upstream docs. Costs and the limits' reasons:
[reviews/SW-5578-commit-check-cost.md](reviews/SW-5578-commit-check-cost.md)
(D3877, D3879):

- `rustfmt --check` on the staged `.rs` files (the dev shell's toolchain);
- `dev/hooks/stitchwort-fmt-check` on the staged `.sw` files: `stitchwort fmt
  --check` with this worktree's (or clone's) own release binary if it has one,
  else with the main checkout's or one from any folder above it (a scratch
  clone sits under the main checkout), else a warning and no check. It covers
  every `.sw` file, as `the_repository_sources_are_formatted` does; `fmt
  --check` itself skips the paths in `DELIBERATELY_UNFORMATTED`
  (`crates/fmt/src/lib.rs`), named or not. A lane that changes the syntax or
  the formatter should build its own release binary first (`task build`, or
  `cargo build --release -p stitchwort-cli`): otherwise the hook falls back to
  the main checkout's older binary and judges the lane's files by it. The hook
  is `verbose` in `flake.nix`, so prek shows the skip warning (it hides a
  passing hook's output otherwise).
- `dev/hooks/stitchwort-check` on the staged `.sw` files (SW-5578): `stitchwort
  check` with the same binary lookup and the check cache, `STITCHWORT_JOBS=2`. It always reads
  this checkout's own `crates/elab/src/std` (`STITCHWORT_STD_DIR`), even with
  the main checkout's binary, so a staged std change and the files that use it
  check together (SW-6099); the binary is this checkout's own if built, else
  main's, as above (no mtime comparison). The script is read from the
  checkout, so existing worktrees pick the fix up without `nix develop`.
  A std file is checked with `--std`; an `examples/accept/*.sw` file by itself;
  any other file in a project (aoc, tools/fmt, games/rogue, an
  `examples/projects/accept` project, ...) by its own `namespace` alone, from
  the project folder, with `check --exact` (SW-5592: without the namespaces
  under it, which a plain `check Syntax` or `check Fmt` includes). Measured
  on a lane's checkout at load 6 to 10, after a change to the file that adds
  a definition: `Lexer.sw` 14 s (plain `check Syntax`: over the 90 s cap),
  `Rules.sw` 39 s (plain: over 90 s). A whitespace-only change leaves the
  other namespaces cached, so plain `check` took 21 s and 41 s there and
  `--exact` 30 s and 38 s: the edited namespace's own check is then the
  cost, which `--exact` can't remove. `FollowsBase.sw` 9 s plain, 15 s
  `--exact` (noise at that load) Not checked: `docs/`,
  `reject` and `goals` examples, a file with no `namespace`. Errors refuse the
  commit and are printed; open holes (`?`) pass, though aoc's
  `open-goals: error` makes `check` exit 1 on one. Let through with a warning:
  no release binary; a binary older or newer than the std (the "prelude doesn't
  declare ..." or another internal error; run `task build`); and 90 s in all
  (`HOOK_BUDGET` seconds, in the environment, changes it). Its last lines then
  name each file `NOT CHECKED` (SW-7892): that is no check, so make it yourself.
- `dev/hooks/cargo-check-merge`: `cargo check --all-targets -p CRATE...` (so
  the tests compile too, 6 s more for the elaborator, SW-8928) for the crates under
  `crates/` whose `.rs` files a merge changes (the index against `HEAD`), with
  the flake's toolchain, for at most 90 s and 30 more for each crate (then let
  through with a warning; SW-8954). Two hooks
  run it, because git runs `pre-merge-commit` only for a merge without
  conflicts and `pre-commit` for one that had them (the second does nothing
  unless `MERGE_HEAD` exists, so ordinary commits aren't checked). The
  `pre-merge-commit` stage is git-hooks.nix's `stages` option
  (`modules/hook.nix:192-198`, with `"pre-merge-commit"` in
  `modules/supported-hooks.nix:11`; `modules/pre-commit.nix:532` installs a shim
  per stage). A merge with no Rust change costs about 0.2 s; one that changes
  a small crate, 1 to 4 s warm, 13 to 26 s on a first build.

A refused commit lists the files; run `stitchwort fmt FILE` (or `task
fmt:repo`, below) or `rustfmt --edition 2024 FILE` and commit again. To commit unformatted files on
purpose, `git commit --no-verify` (also skips the type check; `git merge
--no-verify` skips the merge check). Entering `nix develop` installs the hook
(into the shared git dir, with an absolute `core.hooksPath`, so every
worktree has it) and writes `.pre-commit-config.yaml` (gitignored) in the
checkout. The installed shim has prek's `--allow-missing-config`, so a
checkout without that file (a branch older than the hook, before its first
`nix develop`) commits without the checks instead of failing; run `nix develop
-c true` there to get them.

The generated config names `dev/hooks/stitchwort-fmt-check` by its path in the
checkout, not a store copy, and prek runs it from the repository root: every
worktree runs its own commit's script, so moving a worktree to another commit
never leaves it with an old hook (SW-5530; before, the script was baked into
the config as a `/nix/store` path at shell entry, and a worktree moved forward
kept the old one, which could skip the `.sw` check). The config itself changes
only when `flake.nix` changes the hook list: a worktree older than that needs
one `nix develop -c true`.

## Reviewing a lane

These tiers are current practice (Matt, 16 Nov 2026: "these aren't set in
stone ... the current operating practices we want, and we may change them
in the future"). How deep the orchestrator looks depends on what a mistake
would cost, and on how quietly it would fail:

| Kind of change | Review |
|---|---|
| Paper (designs, research) | Read the conclusions and decisions. Check that sources are cited and that claims are marked measured or estimated. |
| Mechanical (renames, sweeps, snapshots) | DeepSeek: every line. Sonnet: the diff's size and shape, plus a sample of hunks. |
| Ordinary feature or fix | The report, `git diff --stat`, and the core logic hunk read. A bug fix has a failing-first test. A user-visible change updated the guide and `syntax.md`. |
| New or restated theorems | Each statement checked against its name and doc (D2436). A new assumption a top theorem takes (a hypothesis record, a parser or printer fact, a `Prop` about a function's behaviour) comes with a closed term or example in the same lane, or the lane goes back: reading can't tell an assumption that can never hold (D3684, Matt, 18 Nov 2026; SW-4017 found `FrameRest.others` false, so its theorems had been vacuous for days). |
| Generates kernel terms, weakens a theorem, changes a tactic's meaning, touches a safety check | A separate Opus review lane before merge, or Fable for the kernel and soundness. It gets the code, not the orchestrator's conclusion, and the lane fixes what it finds. The lane and the review run the soundness set on the branch. |

Every review also:

- reads what the lane says it didn't do or wasn't sure of;
- files its findings;
- checks the lane kept to its brief;
- skims `git diff --stat` for anything unexpectedly wide: hashes, pins,
  snapshots, files outside the brief. Wide changes are where narrow checks
  miss things. On 16 Nov 2026 a std change moved 268 hash snapshots and a
  native's pin, and its merge check saw neither.

A measurement document in `docs/reviews/` (such as
`SW-2182-search-misses.md`) keeps the exact inputs beside its table: the
statements or probe files, and the command that runs them, so the result can
be rerun. SW-2186 had to rebuild SW-2182's probe files from a log.

Once a lane's result is merged or dropped, its agent is stopped with
`TaskStop` in the same step as `worktree:rm` (Matt, 3 and 16 Nov 2026: no
zombie lanes).

## Merging

A failed merge must stop everything after it: the board edits, the commit
and the worktree removal all assume it worked. On 6 Nov 2026 two merges
joined with `;` carried on past a conflict: `git commit -qam` committed the
conflict markers as the merge, the second merge never ran, and
`task worktree:rm` deleted both lane branches. The same day a merge piped
through `grep CONFLICT` hid its failure the same way. So:

- Merge with `task lane:merge`, joined to the steps after it with `&&`. It
  refuses a main checkout with uncommitted changes (commit board edits
  first), keeps main's side of a conflict that is only in
  `board/tickets.json`, aborts any other conflict, and exits non-zero unless
  the lane's tip is in `main` afterwards. `task worktree:rm` in turn refuses
  a branch not merged into `main`, or a worktree with uncommitted changes
  (a lane still at work), unless given `FORCE=1` (14 Nov 2026: a merge that
  never started, and a test of the task itself, each cost a lane its work):

  ```
  nix develop -c task lane:merge MSG="Merge SW-N: …" TRAILER="…" -- SW-N \
    && board/board commit N $(git rev-parse HEAD) && board/board move N done \
    && git commit -m "Board: SW-N done" board/tickets.json \
    && nix develop -c task worktree:rm -- SW-N
  ```

- Never pipe a merge's output, and never run `git commit -a` in the same
  chain as a merge.
- Remove a worktree only after the merge commit is confirmed.
- `task worktree:rm -- SW-N` deletes the branch `lane/SW-N` as well as the
  worktree. When the branch must survive (work held back, an optional change
  for Matt), run `git worktree remove .claude/worktrees/SW-N` instead. A
  deleted branch is recovered from the reflog or `git fsck --unreachable`;
  `git branch lane/SW-N` doesn't recreate it, it points a new branch at the
  current `HEAD`. With `SCRATCH=/path`, `task worktree:rm SCRATCH=/path --
  SW-N` also deletes the lane's scratch subfolder `SCRATCH/sw<N>`
  (SW-4353 gives `sw4353`) if it exists, and prints what it removed; without
  `SCRATCH` it behaves exactly as before.
- A lane that adds examples needs their hash snapshots. After merging one,
  check `git status` for its new `.snap` files; if they're missing, make them
  with `task snap:hashes NAME=<their file names>`.

- Several lanes for one batch go into the batch's own checkout with
  `BATCH_TREE=FOLDER MERGE_TRAILER="…" dev/lane-shell dev/batch-merge REF
  MESSAGE`, which exits 1 unless REF is in the batch afterwards. For a change
  to the elaborator, `dev/lane-shell dev/lane-suite FOLDER COMMIT LOGS` runs
  the examples suite on the lane's final commit first.

## Checks after a merge

(D2221, Matt, 2 Nov 2026; batches since D2392, Matt, 5 Nov 2026; D3545
and D3546, Matt, 13 Nov 2026.) The orchestrator merges every reviewed lane
that is waiting in one go, then
starts one background verifier over the batch, a Haiku agent, with a short brief: the merge commit,
the exact commands to run on `main` (`task test:affected` with its
filterset, and for a proof lane `task audit:touched --
<Namespace>` from the project's directory, e.g. `aoc/`), and nothing else.
It runs them one after another, never in the background, changes nothing,
and reports pass, or each failing test with the first lines of its output,
plus the wall time and `uptime` before and after. The orchestrator carries
on meanwhile; lanes that finish close together share one verifier, and the
others wait for the next batch, so the tree doesn't change under it. A
failure becomes a fix for an agent, or the merge that caused it is reverted;
bisecting a batch's merges is cheap while the batch is unpushed. Only one
verifier runs at a time, and none while timing-sensitive work is running.

After each batch the tests run are a selection that fits the change, not a
fixed set (SW-1098; D2255, Matt, 3 Nov 2026). It is a quick sanity check of
what came in, made of the same narrow, named tests a lane runs:

- the batch's new or changed tests and examples, by name;
- hash snapshots for the touched examples only, or the prelude ones for a
  std change.

That is about a minute of tests, run like a lane's (`nice -n 19`, two test
threads). Whole example suites, all hash snapshots, the soundness set,
std-loading pin tests and guide checks are left to Overmind.

A batch that changes hashing or the check cache also runs
`package(stitchwort-driver) & binary(projects) & test(/trial::|check_cache::digest/)`
(the trial check and the interface-digest keys): the quick tier runs only
one `projects` test, so these are in no tier's quick run (SW-4779).
A batch that changes `std/core` or `crates/elab/src/cache` also runs
`package(stitchwort-driver) & binary(projects) & test(/core_entry/)`: the
differential tests that a core replayed from its entry equals one
elaborated, which carry the completeness of SW-4814's state list
(SW-4814 Fable review).
(The recursion audit that SW-5127 added is in step 4's guard set.)

When something slips past, it is fixed or reverted; the merge check does
not grow to cover it. Matt, 16 Nov 2026: "We want to be really
parsimonious, really selective with the tests that we run at merge time
... we don't want to just keep burning time running bazillions of tests
that are just passing and slowing down our active work ... If we hit a
bug, we can roll back." That day's checks had crept to 2½–3 min each,
unthrottled, and held the machine's load at 40–60. What it misses is caught later by Overmind's rolling broad check,
which runs the quick tier and the whole-AoC and roguelike `check --no-cache`
of each newly pushed commit, about an hour behind, and reports only new
failures with the last passing commit.

1. The verifier refreshes the inventory (`nix develop -c task test:inventory
   -- --junit target/nextest/quick/junit.xml`), which lists every test with
   its profiles and last known time. Times come from nextest's JUnit files;
   each run folds in, the latest wins. `task test:selected` folds its own
   JUnit times as it ends, so the next run cannot overwrite them unread.
2. It works out the selection. `nix develop -c task test:affected --
   --dry-run --range OLD..NEW` (OLD the commit before the batch's first
   merge) does it by rule (`dev/test-affected.toml`; docs/testing.md, "The
   affected-test selection"): a filterset, `EXAMPLES`, an estimate and what
   it cut to fit the 90 s budget, always including the fixed core (core,
   syntax, one AoC day). The verifier takes that as the start and adds what
   the diff needs beyond the rules, following [test-selector.md](test-selector.md)
   with the lane's report and the inventory.
3. It runs the selection: `nix develop -c task test:affected -- --range
   OLD..NEW` as it stands, or `SELECTOR_ESTIMATE=N [EXAMPLES=x] nix develop
   -c task test:selected -- '<filterset>'` for an edited one. Both run `task test:features` and
   `cargo fmt --check`, then nextest as `test:quick` does, and logs a line
   to `dev/selector-log.tsv`.
4. After every code merge (Rust or std, not board or docs only), it runs
   the guard set, `nix develop -c task test:guards`: cheap tests that pin
   incidental detail and drifted unseen in the 6 to 10 Dec 2026 batches
   (SW-6454, SW-6490), in one nextest call at two threads. It holds
   elab's `held_size_is_bounded`, `unrecorded_accessors_are_called_only_from_listed_files`
   and `bare_body_reads_are_pinned`; the driver's `proofs` tests
   `eta_hold::`, `decision_search::` and `cost_audit::`; the check
   cache's `check_cache::shadow::` projects; and core's
   `self_recursion_is_guarded_or_stated`. 62 tests; 86 s of tests at two threads on a loaded machine
   (10 Dec 2026), the slowest being the two `eta_hold` runs at 30 s each, so
   it runs beside the selection, not after it. The list lives in the task's
   filterset in `Taskfile.yml`.

A batch's whole check is the 90 s selection plus `task audit:touched` for a
proof lane's namespaces, and nothing else. **Push after each verified batch,
with no quick-tier run first** (D3545, D3546, Matt, 13 Nov 2026: "I don't
care about main being broken ... As long as we are going to detect it and
fix it later"). Overmind's rolling broad check reports what the selection
missed, with the last passing commit; main may be broken for a while, and
what it finds is fixed or reverted. Board-only commits wait for the next
push. The inventory is refreshed only when a batch adds or renames many
tests.

Ways a selection has gone wrong before (5-6 Nov 2026), each turning a
two-minute check into six or more:

- Pick test names, not whole binaries or packages beyond core and syntax,
  and look up how long the slow ones took before including them. All of
  `package(stitchwort-web)` pulled in the every-AoC-day test (about 3.5
  min); `search` single tests take about 350 s under load, and all of
  `goal_index` 280 to 510 s (its parts 12 to 116 s each, SW-8027);
  the lsp memory tests about 30 s each.
- `test(=name)` must match the whole name, module path included: the web
  crate's tests are `project::tests::…`, so `test(=every_aoc_day…)` selects
  nothing. Compare nextest's "N tests run" with what you expected.
- A filter naming a binary that doesn't exist makes nextest fail before any
  test runs, which through a `grep` looks like a pass. Check for nextest's
  Summary line.
- A Haiku verifier saves the estimator's output to a file and greps it for
  `ESTIMATE`, rather than piping it through `tail`.

**After a core-language lane** (record eta, `match`, the kernel), the
verifier may add one whole-AoC and roguelike `check --no-cache` in the
background, if it takes two or three minutes (D2507, Matt, 6 Nov 2026: "two
to three minutes is okay, but not 20 minutes"); it stops at 6 minutes and
reports. Measured 6 Nov: 1 min 10 s on a quiet machine, 2-3 min loaded,
plus the release build. Lanes don't run it; any other wide check needs
Matt's agreement first.

## Lane checkouts

The orchestrator makes every lane's checkout itself, from the main checkout,
and deletes it once the work is merged or dropped (D2193, D2200, Matt,
2 Nov 2026):

| | Make | Delete |
|---|---|---|
| Claude lane | `task worktree:new -- SW-N`: `.claude/worktrees/SW-N`, branch `lane/SW-N` | `task worktree:rm -- SW-N` |
| DeepSeek | `task scratch:new -- sw-N`: `.claude/worktrees/scratch-sw-N`, no remote | `rm -rf` the folder |

- Both start from local `main`, so they have everything committed but not
  yet pushed. Claude Code's own `isolation: "worktree"` isn't used: it
  starts from `origin/main`.
- Both build through **kache**, a compiler cache (in the devShell), set up
  in `.claude/worktrees/.cargo/config.toml`, which the tasks write and cargo
  finds above each checkout. A new checkout's first release build takes about
  9 s once another checkout has built the same code (72 s cold). Build-script
  runs aren't cached, so the driver's build fingerprint is always computed
  afresh. The main checkout doesn't use kache: every merge is built and
  tested without it. The same file switches off two of kache's shortcuts
  (see "kache and stale artifacts" below); `task kache:config` rewrites it
  without making a checkout.
- Both clone the AoC, roguelike and `tools/fmt` check caches
  (`.stitchwort/`) copy-on-write, so a first `stitchwort check` of AoC
  takes about 3 s, not a minute. `worktree:new` then runs `task build` in
  the new checkout (SW-7357), printing cargo's progress and the seconds it
  took, so the lane's first build is already done when its brief arrives:
  about 2 minutes at load 11 with kache warm (20 Dec 2026), longer when the
  compiler crates changed since another checkout built them. It runs in the
  foreground of the task, so start the task with `run_in_background` and
  begin the brief meanwhile; `NOBUILD=1` skips it. `scratch:new` doesn't
  build (a DeepSeek clone's first build fills it through kache). A failed
  build only warns: the checkout is usable.
- Run cargo through `nix develop -c`: the devShell sets
  `CARGO_PROFILE_RELEASE_INCREMENTAL=true`, which is part of the release
  profile's fingerprint. A bare `cargo build --release` outside it
  recompiles the workspace's own crates into a second set of artifacts (SW-7357;
  see "Features" in `docs/testing.md`).
- The recipe is in `Taskfile.yml` (`LANE_SETUP`), so it changes in one
  place. Measurements behind it: sccache and a cloned `target/` were tried
  first (66 s and 48 s).

The orchestrator runs `task disk:sweep` weekly in the checkouts that build.
For the checkout it runs in, it runs `cargo sweep --time 3` on `target/`'s
profile directories through `nix shell nixpkgs#cargo-sweep` (cargo-sweep
isn't in the devShell; sweeping `target/` itself would walk into
`target/bench` and `target/trace`), then deletes each directory directly
under `target/release/incremental` and
`target/*/release/incremental` that is more than two days old; cargo-sweep
judges by file access time and misses these (15.5 GB of them were found on
20 Nov 2026). It warns, with the size, if `target/debug` exists (nothing in
this repo should build debug: the Taskfile's tests use `--release`), and
prints `target/`'s size before and after and `df -h`. It never touches
`target/bench`, `target/trace` or anything outside `target/`. `DRY=1` lists
what it would delete, with sizes, and deletes nothing; `TARGET=DIR` points
it at another `target/`.

### A lane from start to end (SW-8939, SW-8940)

`LANE_SCRATCH_ROOT` is the session's folder of scratch folders; the one of
SW-N is `lane-N` in it. Set it for these three.

1. **Before the brief:** `task lane:ready -- [--folder DIR] SW-N [BRANCH]
   [CRATES]`, in the background. It puts a new or a used folder on the
   branch (never one with uncommitted changes), builds the compiler and the
   tests of CRATES, fills a library cache in the scratch folder and writes
   `STATE.md` there: the base commit, the compiler and its library, the
   baseline, the tests that already fail and the snapshots not yet recorded.
   The brief then says only "read STATE.md". The last two come from the file
   that `dev/batch-state LOGS` writes as the last step of a batch's check
   (its form is at the top of the script).
2. **The lane's last step:** `task lane:check -- [--examples NAMES] FILTER…`,
   one place in the queue for the last build and all its checks.
3. **After the merge, before the branch is deleted:** `task lane:close --
   --dry-run SW-N`, then without `--dry-run`, in place of `rm`: it copies the
   probes that a ticket, a commit or a `--report FILE` names to
   `docs/reviews/SW-N-probes/`, for you to commit, and deletes the folder.

**The shell and the build queue.** `dev/lane-shell COMMAND` runs a command in
the development shell without starting nix (4 to 12 minutes with a dozen
lanes). Its `cargo` waits for one of four build slots, first come, first
served (`dev/build-slot`, which has the load limit). A batch's check writes
its PID to the file `verifier` in the slots' folder, which leaves the lanes two
slots, and sets `BUILD_SLOT` for itself. `dev/memguard-each PID MB` stops any
one process below PID that grows too big. The queue, the saved shell and the
last batch's facts are in the common git folder, in `lanes/`, shared by all
worktrees (`LANES_DIR`, or `LANE_SLOTS` for the queue alone, name another
place). `python3 dev/lanes_test.py` tests all of these.

### kache and stale artifacts (SW-2936, 11 Nov 2026)

**What happened.** SW-2932's lane edited `stitchwort-elab`, then built the
CLI, and the driver could not see the new methods: kache had served an
`elab` built from the code before the edit, until the lane cleaned and built
with `RUSTC_WRAPPER=` empty. It was not cargo's fingerprints (a worktree's
`target/` starts empty; `worktree:new` clones only the check caches) and
not a feature or path-remapping mix-up. It was kache's key.

**Cause.** kache 1.0.0 (nixpkgs) has a compile-first path: when it has an
input record for a crate (the list of files the last build read) and the key
predicted from it misses, it runs the compile and only then derives the key,
by hashing the files the compile's dep-info lists, as they are *after* the
compile. A file saved while rustc runs (a lane's editor, on a compile that
took 116 s under load) gives artifacts of the old code stored under the key
of the new content. Every later build of that content, in that checkout or
any other with the same key, is a hit that restores the old code. Upstream
fixed it in 1.1 (kunobi-ninja/kache#1489, "never store a compile-first
result after a source changed mid-compile"): the store gate acted on the
changed-file flag only with `modified_input_guard`, which is off by default.
It showed in kache's event log (`~/Library/Caches/kache/events.jsonl`): the
`elab` entry stored at 20:41 lacked `BrokenTest` (checked in the stored
blob), but its key's `sources` hash was the same as the later builds
that did compile it; four later builds hit it; no pre-pass ran
(`dep_info_runs 0`, about 100 files hashed, not 6,000).

**Reproduction.** `dev/kache-stale-check` (below) does it in 40 s: build
`elab`, edit it, start a build, edit it again six seconds into the compile,
build once more with no edit. On kache's defaults the last build is a
`local_hit` taking 0.2 s and the artifact lacks the second edit. Adaptive
incremental compilation hides the bug in a checkout that has edited the
crate before (it compiles outside the cache), so the check turns it off; the
lane's first compile in a fresh checkout is the exposed case.

**Fix.** `.claude/worktrees/.cargo/config.toml` (`KACHE_CONFIG_SETUP` in the
`Taskfile.yml`) sets `KACHE_DEFERRED_DISCOVERY = "0"`, so a missed key is
re-derived by the dep-info pre-pass before the compile, from the files as
rustc will read them (about 0.5 s per miss), and `KACHE_MODIFIED_INPUT_GUARD
= "1"`, so a result is not stored when a keyed file was written after the
compile began. Each alone made the check pass; both are set. The check fails
on defaults and passes with them.

**Applying it.** The file is shared by every checkout and untracked: run
`task kache:config` in the main checkout (or any `worktree:new`) once after
merging; the next build in each checkout uses it. Entries stored before the
fix stay in the cache; one for a crate name and `-C metadata` (the checkout's
path) that no later checkout shares is harmless, but `kache purge
--crate-name stitchwort_elab` (and the other `stitchwort_*` crates) removes
any. `task kache:check` after changing kache's version or this file.
The real fix is kache 1.1 or later (the nixpkgs one is 1.0.0; upstream is at
2.0.x): when the pin moves, the switches can go, and `task kache:check`
shows whether they are still needed.

**Which results could have been affected.** Only lane builds in checkouts
under `.claude/worktrees` (the main checkout, the verifier and the quick
tier build without kache, so a merged result was never kache's). The
symptom is usually loud (a method or type "not found", as in SW-2932) but a
body-only edit would run the old code with no error. A lane is suspect if it
edited a workspace crate while a build of that crate was running, in a
checkout that had no earlier build of it, and then saw a result that
disagrees with its code. Kache's log keeps the builds with their times
(`kache explain <crate>`, or `events.jsonl`: a `miss` with `dep_info_runs` 0
and `key_hash_hits + key_hash_misses` near the crate's file count was keyed
after its compile); compare each such compile's interval with the lane's edit
times. A clean rebuild with `RUSTC_WRAPPER=` empty is the test of one run.

### Timing a check, and before-and-after binaries

- **A copied binary finds std too (SW-4789).** If nothing else is found, a
  binary looks in the tree it was built from, so a copy kept to time
  "before" against "after" (`cp target/release/stitchwort $SCRATCH/before`)
  reads that worktree's `crates/elab/src/std` as it is now. Give
  `--std-dir <checkout>/crates/elab/src/std` when the copy must read a
  different tree (the "before" side of a std edit), or once the worktree is
  gone.
- **Per-declaration times:** `stitchwort check --no-cache --timings=all NS`
  from the project's folder prints each namespace's and each declaration's
  elaboration and kernel time; `--only THEOREM` checks one theorem and what it
  needs. Run each side two or three times, one run at a time, since timings
  move by 10 to 30% between runs on a loaded machine; a cached namespace
  isn't timed, hence `--no-cache` (or a fresh copy of the project), or
  `--no-project-cache` to keep the library cached (SW-4533). A definition's
  generated equations have their own row, `NS.f (equations)`, not counted in
  `NS.f`'s (SW-7099); rule them out before profiling the kernel.
- **Where the time goes inside a check:** on macOS, `sample <pid> 10 -file
  out.txt` while the check runs. To give it a run long enough to sample,
  check many copies of the slow theorem (renamed `t1`, `t2`, …) in one
  scratch file.
- Wait for a quiet machine with task load:wait -- 8 before timing.
- Summarise a profile with dev/prof-summary.py.
- **Reproducing editor behaviour without VS Code:** `nix develop -c python3
  dev/lsp-probe.py FILE --open --wait-diagnostics --hover 10:5 --completion
  11:8` drives `stitchwort lsp` over stdio, answers the server's requests,
  and prints each step's time and result (SW-5106).

### Example sweeps, snapshots and std terms (SW-4682)

- **One test per kind.** `examples::accepted_examples_check` (and the
  rejected, goal and soundness ones) is a single test that runs every
  example of its kind, with `EXAMPLES` (a comma-separated list of name
  parts, which `task test:example NAME=...` sets) choosing which. Widening
  that filter, or leaving it out, runs the whole suite; nextest's `test(...)`
  can't pick one example. Name the examples you touched.
- **Checking or recording a few examples, with nothing to build.** `task
  example:run NAME=a,b` checks them with this checkout's compiler, or
  `COMPILER=PATH`, against their snapshots, about 2 s each; `UPDATE=1`
  records. `NAME` holds parts of names; with `EXACT=1` they are whole names
  (`NAME=list EXACT=1` is `list.sw` alone). The few things only `task test:example` checks are at the top of
  `dev/example-run`.
- **An example's hashes, with no test binary.** `task snap:hashes NAME=a,b`
  records them and `task test:hashes NAME=a,b` compares them, naming the lines
  that moved, with this checkout's compiler if it is up to date or with
  `COMPILER=PATH` (and `STD_DIR=DIR`); only if neither can be used is the
  `library` test built. Under them is `stitchwort dev hashes FILE…`, which
  prints the lines of any file or project folder, an example or not, and with
  `--compare` or `--write` reads or records its snapshot. `prelude` in place of
  a file is the whole library, checked from source (minutes). The test and
  the command make the lines in one place, `stitchwort_driver::hash_snapshot`
  (SW-8743).
- **Was this hash snapshot stale before my change?** Give a compiler from
  before it, one that has `dev hashes`, with its own library beside it:
  `task test:hashes NAME=a,b BASE=…/ver-batchN/stitchwort`. Each snapshot that
  isn't as recorded is said to be moved by your change, or stale before it. By
  hand, the same two questions (the example is read as it is now in both, so
  this says nothing of an edit to the example itself):

  ```sh
  ver-batchN/stitchwort --std-dir ver-batchN/std dev hashes --compare examples/accept/a.sw
  target/release/stitchwort dev hashes --compare examples/accept/a.sw
  ```
- **The hashes of one namespace, or of one library file.** `stitchwort hash
  Shop.Spec` (or a declaration's name) checks that namespace and what it
  imports, not the rest of the project; `stitchwort hash --std Nat/Arith.sw`
  (or `Std.Nat.Arith`, or `Std.Nat.addComm`) loads that library file and what
  it uses. To see what a change moved, run it with both compilers, each with
  its own library, and compare (SW-8640).
- **A test whose binary is built** runs without cargo's queue: `task
  test:ready BIN=library TEST=NAME`. It refuses a binary older than its
  sources. What a compiler was built from: `stitchwort version`.
- **Hash snapshots exist only for `accept/` and `extract/` examples**
  (`hash_stability::examples`); rejected, goal and soundness examples have
  none, so adding one there needs no `snap:hashes`.
- **Why the check cache did or didn't answer.** `STITCHWORT_CACHE_DEBUG=1`
  (any value but empty, `0` or `false`; see docs/testing.md) makes `check` print `check cache: …` lines on stderr: per
  namespace `replayed from its entry`, `loaded from its interface entry`,
  `carried over`, `elaborated`, `a miss: WHY`, `not skipped: WHY`, and `written,
  digest HEX, SHAPE` for an entry it wrote; the same for library files
  (`std file F: …`), and for the core (`the core: loaded from its entry`, or
  `the core: a miss: WHY`). After a namespace's `elaborated` line, indented
  lines show what its key (not its digest) was built from: its `source HEX`,
  then one line per dependency, `DEP: digest HEX, imported names N` or `DEP:
  text HEX` (a dependency with no digest is keyed by its text): the changed
  input is the line whose hash changed. The digest tests are in
  `crates/driver/tests/projects/check_cache/digest.rs` (SW-4777).
  To show a change kept the check-cache keys, don't read entry file names:
  `dev keys` prints each namespace's key, digest and edges and `task
  cache:compare -- A B` compares two cache folders by unit and key, ignoring
  the build (docs/testing.md, "Check-cache switches"). The recipe: run
  `stitchwort dev keys --cache-dir /tmp/keys-main` with main's binary and
  `--cache-dir /tmp/keys-lane` with the lane's, from one project folder, then
  `task cache:compare -- /tmp/keys-main /tmp/keys-lane` (exit 0: same keys).
- **Whether the kernel or the elaborator refused.** `STITCHWORT_KERNEL_DEBUG=1 stitchwort check FILE` prints each kernel refusal to stderr as it happens (name, code, message, span), so a diagnostic with no such line before it is the elaborator's. See "Kernel debug switch" in `docs/testing.md` (SW-4982).
- **The examples in one library file's docs, or of one guide chapter.**
  `check --std` says nothing of an example that doesn't compile. With a
  compiler that is already built, `stitchwort dev examples Sql/Laws.sw` (or
  the file's path) checks that file's and runs their tests, and `stitchwort
  dev examples docs/guide/12-write-a-service.md` does the same for the files
  in `docs/guide/examples` that the chapter quotes. Run it in a folder that
  has a filled `.stitchwort/cache`, or give one with `--cache-dir`: else it
  checks the library first. That the chapter's quoted blocks are up to date is
  `task guide:refill CHAPTER=…` (SW-8637).
- **Comparing a std declaration's kernel term between main and a lane.**
  `STITCHWORT_DUMP_KERNEL` prints nothing for a declaration the check cache
  answers for, which is every library declaration in an ordinary `check`. Use
  `check --std`, which checks the named library file in full without the
  cache, with the declaration's full name: `STITCHWORT_DUMP_KERNEL=Std.Nat.zeroAdd
  stitchwort check --std --no-cache Nat/Arith.sw 2>&1 | grep -A2 'kernel
  dump'`. Run it once with each side's binary and `--std-dir <that
  checkout>/crates/elab/src/std` (a copied binary can't find its library: see
  above), and `diff` the two outputs. The dump is the term the kernel is
  given, so it also differs when the elaborator changed and the std file
  didn't.

## The test tiers

Tests run in tiers with time budgets ([testing.md](testing.md#tiers)), so
that most of the time the tests being run are fast ones:

- **lane**, under 10 s: a lane runs `task test:lane AREA=…` for the area it
  changed, and `task test:one -- -E 'package(..) & binary(..) & test(..)'` for the
  tests it touched (a filter naming no `package(...)`, such as a bare name,
  is refused unless `WORKSPACE=1`, SW-6993), while it works. `test:one` builds every test binary of the packages the
  filter names (the driver's eight, about 50 s after a library edit), but
  when the filter names one package and one plain binary it builds only that
  binary, as if `BIN=projects` were given (about 30 s for the same edit,
  SW-4705, SW-4717; `task test:one -- -E 'package(stitchwort-driver) &
  binary(projects) & test(…)'`).
- **quick**, under 90 s on a 10-core M1 Pro: `task test:quick`, run by
  Overmind's rolling broad check on each pushed commit (D3546), not per
  batch; a batch's verifier runs a selection instead (`task test:selected`).
- **broad**, long: `task test:broad`, or `nix flake check`
  (`task test:gate`), with Matt's approval or in compute mode: the quick
  tier plus the corpus sweeps on their samples, formatting, clippy, the
  examples and their snapshots, hash stability and the benchmark baseline,
  and `debug-builtins` (the
  `stitchwort-driver` `builtins` test binary, which loads the prelude, built
  and run in the debug profile so overflow checks and `debug_assert!`s are
  exercised; every other check is release).
- **all**, hours: `task test:all`, every test over the whole corpus; paused
  (Matt, 12 Nov 2026). It is also the tier that checks the library from source:
  nearly every session of its sweeps, the example runner's included, checks the
  library files it uses again, as a second guard beside `hash_stability`'s
  `prelude` ([testing.md](testing.md#the-test-std-cache)). So
  `STITCHWORT_TIER=all` is not how to run every example: 28 minutes gave no
  result (25 Dec 2026). The broad tier runs every example too, with the library
  from the cache.

Every tier's nextest profile sets a slow-timeout with `terminate-after`, so a
hung test is killed and fails the run instead of running forever: the lane
profiles inherit the default profile's 60 s × 10, quick is 60 s × 5, and broad
and all are 120 s × 10.

New files must be `git add`ed first, since the flake only sees tracked
files. Long runs (the broad tier, browser tests, builds) go in the
background.

Before committing, run `stitchwort fmt` on the `.sw` files you touched. In a
lane worktree the command is the worktree's own `target/release/stitchwort fmt
<file>`, since `nix develop -c stitchwort` is not on the `PATH` there. The
test `crates/cli/tests/tools/fmt.rs` fails, naming the files, if any tracked
`.sw` file is not formatted. It skips `examples/reject`, `examples/soundness`,
`examples/projects/reject`, `crates/fmt/tests/it/golden` and the rest of
`DELIBERATELY_UNFORMATTED` (`crates/fmt/src/lib.rs`), so leave those as written.
`task fmt:repo` formats every tracked file but those, with the compiler already
built or `COMPILER=PATH`, and prints what it changed: for a change to the
formatter, or a sweep. `CHECK=1` only lists them.

The formatter chooses every line break itself, from the code's structure, in
120 columns; you keep only your blank lines and the comments
([formatter-style.md](proposals/formatter-style.md)). A file whose
formatted text fails the safety checks (same tokens, comments and syntax
tree) is not changed: `stitchwort fmt` says "formatter bug" and names the
first difference, and the editor warns once per document version. That is a
bug to report; `stitchwort dev fmt-tree FILES` lists every such file.

`stitchwort` is not on the `PATH` inside `nix develop`: run
`nix develop -c task fmt:sw -- web/guide/14-map-set.sw` (which builds first),
or `target/release/stitchwort fmt FILE` after a build. File arguments are
relative to the folder you run it from, never to `--project`, so a "No such
file" for a tour page means the command ran from the wrong folder (SW-2618).

The orchestrator pushes `main` after each verified batch, with no quick-tier
run first (D3545, D3546, Matt, 13 Nov 2026). Overmind's rolling broad check
runs the quick tier and the whole-AoC and roguelike `check --no-cache` of each
newly pushed commit, about an hour behind, and reports only new failures with
the last passing commit. Main may be broken for a while; what it finds is
fixed or reverted. Board-only commits wait for the next push. Lanes never
push.

## Stopping a lane's own test runs

Every worktree builds test binaries with the same names (`target/release/deps/<name>-<hash>`),
and VS Code's `stitchwort lsp` shares the release binary's name. A bare
`pkill <name>` or `killall` therefore also kills the same tests in other
lanes and the verifier in the main checkout (three SIGTERMed runs on the night
of 6 Nov 2026, SW-1774). A lane stops its own processes with
`dev/stop-mine`: it signals only processes whose executable lies under
`<this checkout>/target/` (an absolute-path prefix match) and their
descendants, and prints each one. `dev/stop-mine --dry-run` only lists them;
`dev/stop-mine --tree PID` stops one pid and its children, refusing a pid
whose executable is outside the checkout. A lane never runs `pkill` or
`killall`.

The orchestrator follows the same rule when it pauses or stops a run: it
selects the run by its process tree (the background job's pid and its
descendants, `pgrep -P` recursively), never by the binary's path. Matching
`target/release/stitchwort` also matches the language server that VS Code
runs from the main checkout (`stitchwort lsp`, `stitchwort.path` in
Matt's settings): on 3 Nov 2026 pausing a broad run that way froze Matt's
editor for about 55 minutes and then killed its server (SW-1110). Check the
list before signalling. In zsh, `kill $pids` doesn't split a
newline-separated variable; use `xargs`.

## Lanes and the task list

Work runs in lanes (up to three at once), each in its own git worktree and
branch ("Lane checkouts" above), merged into `main` in batches (with one verifier over each batch).
The main session orchestrates: it chooses lanes, hands each to a background
agent, then reviews, merges and keeps the board up to date. Agents move their
own tickets as described in [board/README.md](../board/README.md).

- Agents rename a local, hypothesis, function or theorem with
  `stitchwort rename` ([syntax.md, "Renaming"](syntax.md#renaming-stitchwort-rename)),
  not by search and replace: it edits every use, checks that no meaning
  changed, and writes nothing if it did (`--anyway` to fix by hand).
- A library name, which `rename` refuses, is renamed with `stitchwort dev
  rename-library Std.Int.signCases signSplit --dry-run`, then without `--dry-run`
  (`--root DIR` for another checkout, with `--std-dir
  DIR/crates/elab/src/std` before `dev`). It edits the library and the
  programs under `aoc/`, `apps/`, `book/`, `docs/guide/`, `examples/`,
  `games/`, `sf/` and `tools/`, and the trials' apps in `docs/reviews/`, that
  write the name, and writes nothing if one has a new error or warning or a
  hash moves. It takes 10 to 15 minutes and up to 3.5 GB, most of it checking
  the library: give several functions and theorems at once (`OLD NEW OLD NEW`).
  Doc links follow. Then rename by
  hand what it lists: the compiler's sources, documents and comments. The
  snapshots it lists are recorded again (SW-5145).
- Lanes that change performance run the benchmarks before merging
  (`nix develop -c cargo run --release -p stitchwort-bench`) and record an
  intended change with `-- --update`, saying why in the commit. The
  deterministic counts are checked by `nix flake check` (+10% fails).
  For native-code speed, `task bench:instructions -- --save before`, then
  `-- --against before` after the change, compares instructions retired
  over repeated runs (a steady measure under load).
- A lane that proves theorems is told to read
  [proving-guide.md](proving-guide.md) first: its rules (never weaken a
  statement, prove against a spec in the problem's words, report "not
  proved" honestly), workflow, tools, common errors and performance traps.
  Its first table names the pages under `docs/proving/` to read for each
  kind of work. A lane brief that hands out proofs links the guide and
  names those pages.
- A lane that writes or reviews docs or comments follows
  [syntax.md, "What to write"](syntax.md#what-to-write), and its brief
  links it. The standard library is documented in full, and application code
  only where the code can't say it. A brief never asks for higher coverage
  outside std.
- Significant design decisions (soundness, the kernel, language semantics)
  get a design note in `docs/proposals/` first, researched against the
  literature, and wait for the user (and possibly an external reviewer)
  before implementation.
- Questions for Matt in a session get a D number (D1454, D1455, …),
  counting up from the highest in use so each is unique. D numbers are
  handles for the session's open questions, not a permanent record: the
  answer goes on the SW- ticket it concerns. Which questions are his, and
  how many to bring, is under "Decisions" below.
- New findings become tickets in `backlog` (label `bug` for known issues),
  not straight into `next`, unless they block what's in progress.
- Design detail lives in `DESIGN.md` and `docs/proposals/`; tickets only
  track what is to do and why. Finished work is in git log;
  [history.md](history.md) keeps what the old `TODO.md` recorded as done.

To see what the elaborator hands the kernel for one declaration, set
`STITCHWORT_DUMP_KERNEL=<its full name>`: `check` prints that declaration's
zonked type and value to standard error, once. Unset, it does nothing and
costs nothing. Set `STITCHWORT_DUMP_KERNEL_FULL=1` with it to print case trees'
arms (`case x of { Zero => … | Succ n => … }`) instead of `case x of …`. Set `STITCHWORT_BIG_READBACK=<nodes>` to print every read-back
over that many nodes to standard error, with the declaration being elaborated,
the source position and text of the innermost expressions being elaborated
(`at:` the innermost, then `inside:` up to four enclosing ones: look for the
`match`, `let` or `rewrite` line) and a backtrace; unset, nothing changes
beyond one cached read (SW-4630).
`STITCHWORT_DUMP_IR=<definitions>` does the same for the runtime's lowered IR (SW-6630): `stitchwort run` (and `build`) prints those definitions' IR, as `Program`'s `Display` writes it, to standard error before running. The value is a comma-separated list: `*` for every definition, a value with `*` wildcards for whole names (`Std.List.map*`), or a definition's whole name or last part (`bumpAll`, or `Main.bumpAll`); definitions print in the program's order, and one the lowering dropped or inlined prints nothing. Comparing it with `run --machine --profile`'s copy counts shows whether an array operation works in place.
Set `STITCHWORT_WORK_LIMIT=<steps>` to replace the 10-billion per-declaration
evaluation-step limit; it is for tests and debugging, and a check with it set
differs from a normal one only in where `E-RESOURCE` fires.
Set `STITCHWORT_STEP_PHASES=1` and `check --timings` adds a "steps by phase"
table: each declaration's steps split into walk (a walk being elaborated),
unify, apply (an application being checked), read-back and other, summing to
its `steps`; a step counts for the innermost phase running. Unset, it costs
one check per phase entry and the steps are unchanged (SW-4533). Set
`STITCHWORT_ENV_METRICS=1` and the timings report ends with a table of the
closure environments the evaluator extended: how many of each length, and the
share that nothing else held (so could have grown in place); unset, it costs
one cached read per extension (SW-4641). Set `STITCHWORT_RETRY_METRICS=1` and
`check` prints, per declaration that retried, a line `retries NAME: SITE
fires=N rescues=N fails=N; …` to stderr, and `retries total: …` at the end,
for the retries of docs/proposals/error-retry-cost.md §2 (`pure_first`,
`match_named`, `unfold_path`, `lambda_late`, `late_literals`), the last try of a
call whose lambdas were put off to the outermost (`lambdas_held`), a call with a
`_` that a later argument may fix (`holes_by_arguments`), and the three
that redo a whole body (`variables_body`, `settle_body`, `local_retries`;
only results not read from the cache count, so a sweep uses `check
--no-cache`): a fire is a
second attempt after the first failed, a rescue one that succeeded, a fail
one that failed too (`pure_first`'s also say how many were `E-ABILITY`).
`=trace` also prints a line per fire and outcome, indented by nesting, with
the retried expression's position and the first error. A sweep greps
`rescues=[1-9]`. The outcomes are `retry SITE: fired|rescued|failed again`
lines an example's `-- metrics:` header can require. Unset, a retry pays one
cached read (SW-6293). Set `STITCHWORT_PROOF_COUNTS=1` and the report
ends with a table of what full proof irrelevance's rules would change,
read off the proof marks (docs/core.md, "Proof marks"; SW-4671): two values
marked proofs compared "different" (conversion and unifier, innermost
pair), unifier pairs of proofs that solved unknowns inside, `J` into data
stuck on a proof that isn't `byComputing`, one-constructor matches into data
stuck on a proof, and matches of indexed propositions into data the kernel
checked; then the declarations with most of each, and top-level `conv` and
`unify` calls on two proofs by caller. Unset, it costs one cached read per
count. To time or
profile a project's namespaces without paying for the library, add
`--no-project-cache`: the project's own namespaces are checked afresh (their
cache entries neither read nor written) while the library comes from the
cache; `--no-cache` still turns both off.
`check` runs `auto` workers by default (D3742, Matt, 25 Nov 2026), the
cores, at most 8 and one per 2 GB of memory. Lanes and verifiers run it with
`STITCHWORT_JOBS=2` (the repo's `.cargo/config.toml` sets it for tests, and
the `sw:check`, `aoc:check` and `trace` tasks default to it); the load rules
count such a check as two cores. `--jobs 1` or `STITCHWORT_JOBS=1` gives one
job. `rename` and the commands built on the trial (`trial-edits`, `lint
--fix`, the sweeps, `breaks`, `oracle`, `hash`) use as many workers once a
namespace they check has six or more users left to check (SW-5302), so run
them with `STITCHWORT_JOBS=2` too.

### Writing a brief

Every brief states the worktree, the estimate and the targeted tests (CLAUDE.md,
"Test budget"). Every brief that touches `.sw` code also says: "run
`stitchwort lint` on the namespaces (or std files) you touched, before and
after; leave them with no more hints than you found" (D4078, Matt, 13 Dec
2026; Overmind's rolling check reports a rise per area with its commit).
Where a hint's fix would break a proof that relies on the old form, the lane
adjusts the proof (a bridge lemma), not an `@[allow]` (Matt, 13 Dec 2026,
via the AoC session). Some kinds of work also need standard lines, each
added after a lane missed it and a batch failed:

- **Compares other languages or tools:** "verify every claim about another
  system against a primary source (its docs, source, PR or issue page) and
  cite it; leave out what you can't verify, and never mark a claim 'from
  memory'" (Matt, 15 Nov 2026: "you shouldn't do details from memory").
- **Touches the kernel, termination or anything generating kernel terms**
  (the lane, its review, and the orchestrator's verifier): "run the whole
  soundness set, `package(stitchwort-cli) & binary(running) & test(/examples::soundness/)` (seconds),
  against the branch's binary; a review starts there before attacking"
  (15 Nov 2026: SW-3376's wrapper rule was merged, after a Fable review,
  accepting `soundness/proof-irrelevance-07`, and was reverted).
- **Fixes a bug:** "add the smallest test that fails before the fix and
  passes after (a unit test, an example file, a snapshot), and show it
  failing without the fix; if an existing test caught the bug, name it
  instead" (D3608). The orchestrator checks it in review.
- **May add examples:** "new examples get a hash snapshot: `nix develop -c
  task snap:hashes NAME=<the example's file stem>` (comma-separated for
  several), and run `task test:one -- -E 'package(stitchwort-driver) & binary(library) & test(/hash_stability/)'`". `NAME`
  filters example file names, so it's the stem, not `examples` or `prelude`
  (5 Nov 2026: SW-1359, SW-1379, SW-1420; a name matching nothing now fails,
  SW-1440). Run `stitchwort fmt` on a new example before recording its
  snapshots: formatting it afterwards makes them stale. To check them
  without updating, run `task test:hashes NAME=<the same stem>`. For a std
  change, "commit the regenerated prelude snapshot (additions only)"
  (SW-1494): `nix develop -c task snap:hashes PRELUDE=1` records it and
  shows the snapshot's diff. Record only the new hash snapshots
  (`UPDATE=1` with `task test:one`, narrowed to the new examples),
  then check `git status --short -- '*.snap'` that no existing `.snap`
  changed. A std change that gives a function an effect row (`{e}`) also
  renames it in extracted JavaScript (`$e`): run `task test:one -- -E
  'package(stitchwort-cli) & binary(extraction) &
  test(extract::generated_code_is_stable)'` and re-record what changes
  (SW-2002, 18 Dec 2026). Hints come from `stitchwort lint`, not `check` (SW-6993, from
  `docs/agent-feedback/2026-12.md`).
- **Changes a message or note:** "run `task test:examples:mentioning --
  '<old text>'` and re-record what changes (`UPDATE=1` for the same task
  writes them); it finds the examples whose snapshots quote the old text
  instead of running the whole examples sweep" (SW-4667).
- **Deletes or renames AoC lemmas (a sweep):** "grep
  `crates/driver/tests/search_at_aoc.rs` for each name you drop; its cases
  anchor on the days' file text" (SW-2167 broke one; SW-4900).
- **Builds outside `.claude/worktrees`** (a bisect checkout, say): "copy
  `.claude/worktrees/.cargo/config.toml` (`task kache:config` rewrites it)
  into a `.cargo/` folder in a parent of the checkout, or the build runs
  without kache and takes minutes" (SW-4900).
- **Adds files under `examples/goals`:** record each new file's two
  goal-index snapshots with `task test:goal-index NAME=<file name>
  UPDATE=1` (seconds; it reads and writes only that example's snapshots,
  SW-8027), `git add` them, and read them. Never edit them by hand.
- **Changes a std file:** "check it from `crates/elab/src/std` with
  `stitchwort check --std --std-dir . FILE`; `core/*.sw` files may be named
  too, but the core is checked as every session starts, so that only counts
  them; they are covered by the hash snapshot run
  (`task test:hashes ALL=1` checks them; `task snap:hashes ALL=1` updates them)."
- **Changes std core** (Int, Nat, Text, Char, Bool definitions or lemmas):
  "run `task test:one -- -E '(package(stitchwort-cli) & binary(extraction) & test(/bound_to_the_prelude/)) | (package(stitchwort-driver) & binary(projects) & test(compact_text_is_bound_to_the_prelude))'`
  (about 20 s; the three extract tests are
  `extract::text_natives_are_bound_to_the_prelude`,
  `extract::int_is_bound_to_the_prelude` and
  `extract::nat_and_text_are_bound_to_the_prelude` in the `extraction` binary of
  `stitchwort-cli`, and `compact_text::compact_text_is_bound_to_the_prelude` is
  in the `projects` binary of `stitchwort-driver`; naming the binaries stops
  `dev/test-scope` building the whole workspace); if it fails, check the
  computation is unchanged and repin the hash in
  `crates/rt/src/natives.rs`" (the steps in order: [natives.md](natives.md)).
  Natives bind by content hash, so
  editing a definition or anything it depends on unbinds one with no build
  error: on 6 Nov 2026 SW-1558 made an `Int` lemma's arguments implicit and
  `DecEqInt` silently stopped binding (SW-1582 repinned it; SW-1586 is the
  structural fix). The batch's check includes `test(/bound_to_the_prelude/)` for such
  lanes, and `pinned_hashes::every_binding_by_hash_applies_to_the_library`
  (binary `library`), which lists every native by content hash: a proof
  rewritten inside a definition (SW-3603's `calc` conversion of
  `Text.decEqFrom`) moves its hash too, and went unnoticed until SW-3617.
- **Touches comments:** say which rules apply ([syntax.md, "What to
  write"](syntax.md#what-to-write)): std's full API docs, or application
  code's few comments. Never "document every X" outside std. Lanes keep
  writing comments that narrate the next line or the change, so review
  diffs for them.
- **Speed work** (an optimisation, a measured attempt, or a profile that drops
  or keeps one): "add an entry to `docs/performance/log.md`: the problem and
  the profile evidence for it, the change, why results stay the same, the
  measurements (instructions on the benchmarks it touches and the `bench:aoc`
  geomean), what was rejected or dropped and why, and links to the ticket,
  commits and notes". Dropped attempts and accepted regressions get entries
  too, so they aren't tried again unknowingly. The orchestrator checks the
  entry in review (D3444, Matt, 9 Nov 2026: "say what we did, why, what we
  objected to, dropped").
- **Measures native code with two binaries** (main's and the lane's): "give
  each binary its own `--cache-dir`, warm it before measuring, and check
  the cache file's modification time didn't move in a measured run; see
  'Measuring native code: one cache folder per binary' in
  `docs/performance/log.md`" (SW-7250: a shared folder made every run
  recompile, 40 G of a 296 G figure).
- **Times programs:** "book a window with `dev/quiet ask SW-N MINUTES` and
  time inside `dev/quiet run SW-N -- COMMAND` ("Lane count and load")".
- **AoC and other application code:** small domain types, forward-reading
  call sites, statements with operators (CLAUDE.md, "Lane agents").
- **A new AoC day** (Opus, D2427) asks for the gap analysis in its friction
  notes: a newcomer's view, and what would have shortened each step.
- **Every build lane** points at `dev/briefs/lane.md` and its own `STATE.md`,
  and doesn't repeat them.
- **Proofs** link [proving-guide.md](proving-guide.md) and name the pages
  that its first table gives for the work.
- **Design notes and reviews** point at `dev/briefs/` ("Paper lanes" above)
  and ask for few D questions.

#### Brief-writing rules (D3740)

From the first agent-feedback review (`docs/reviews/SW-3779-agent-feedback-review.md`,
section 4): wrong or unchecked briefs were the largest single cost in the
lanes' friction notes (about 180 entries, over 280 stated minutes).

1. **Check every name before sending**: each function, namespace, file,
   flag, task and test filter in a brief is grepped or `--help`ed in the
   lane's base.
2. **Mark guesses as guesses**: a suspected cause says "unconfirmed; first
   show it with a five-line repro on the base".
3. **A proof brief says "if a statement is false, stop and report"** and
   doesn't assert that a step or fact holds unless a check showed it.
4. **Give a pasteable repro, replayed on the base**: a `.sw` file or command
   and its output, not "see SW-N" or a summary. Replay fuzz cases first.
5. **Times and expected results come from a run, not memory**
   (`target/test-timings.json`, the last report); give each named test's
   duration so the lane knows to background it.
6. **Paste or path the reports and notes a lane needs**: never "see SW-N's
   report" unless it is in `docs/reviews/`; never a path in another lane's
   scratch or a deleted worktree.
7. **Say what else is moving**: lanes editing the same files, and tickets
   about to merge that the lane should wait for.
8. **Never ask for what the lane may not run** (whole-package tests,
   full-repo numbers, `ALL=1`): the verifier measures after merging.
9. **Give clock times**: "started 08:33, report at 09:18, stop at 10:03", so
   a compacted context can still tell.
10. **Write briefs with the Write tool or a quoted heredoc**: an unquoted one
    eats backticks. Create the scratch subfolder first.
11. **Kind-specific line**: "ticket: none, don't touch the board" for paper
    lanes; the full `package(...) & binary(...) & test(...)` filter for every
    named test; the commit to compare against for "before" numbers.
12. **A lane that changes evaluation** (`crates/core` `value.rs`,
    `reference.rs`) also runs `the_evaluators_agree_on_the_prelude_and_every_example`
    (`package(stitchwort-driver) & binary(proofs)`, in `differential.rs`) with
    `STITCHWORT_DIFFERENTIAL_ONLY=<example>`, and that example has value
    definitions that exercise the changed rule.
13. **Run tests through `task test:one -- -E '…'`**, which builds only the one
    named binary; raw `cargo nextest run -E` builds every test target. Tests
    run with `--release` (or `task test:one`): a debug build is slow and hits
    debug-only assertions.
14. **A foreground wait stays under 110 s** (the Bash tool moves longer ones to the background): `timeout 105` in the command (about
    110000 ms as the tool's `timeout` parameter).
15. **Say that `task snap:hashes NAME=…` wants an up-to-date compiler**
    (`task build`, or `COMPILER=PATH`): then a named example takes seconds.
    Without one it builds the `library` test binary, which takes minutes:
    start that in the background. Without `NAME` it always runs the tests.
16. **A bug fix's test is written and run failing before the fix**, and no
    source is edited while that test builds, or the "before" run includes
    the fix.
17. **Check the brief's syntax against the crib** at the top of
    [syntax.md](syntax.md): `unfolding` goes after the statement's type, and
    `data` and `record` don't exist (`type T = | A | B`, `type T = { x: Nat }`).

### Commands for a lane that builds

Each task's summary (`task --summary NAME`) has the details.

- `task test:warm`, once after a build that changed the compiler or the
  library, before a test that loads the whole library: it fills the library
  caches that the tests share, with no time limit. The first such test would
  otherwise fill them within its own limit (SW-9165). From empty it takes
  minutes: run it in the background.

- `task build:as -- FOLDER` for a compiler that you keep, to run or to compare:
  it builds, and copies the compiler, its runtime library and std to FOLDER
  only when the build has ended well. `--old PATH` names the one it should
  differ from: two lanes tested an old compiler as their new one in a day
  (SW-9161).

- `task stage:hunks -- FILE` numbers the unstaged changes to a file, and `task
  stage:hunks -- FILE 2 5-7` stages those: for a commit for each ticket when
  one build had several. Then `git commit -F MESSAGE` without naming the file,
  which would commit all of it (SW-9169).

- `task outputs:compare -- BASE=STD NEW=STD PATH...` shows which files two
  compilers say different things of, as `task steps:compare` does for steps
  (SW-8986). PATH may be a folder of examples. BASE and NEW may be the folders
  that `task build:as` made, without `=STD`.

### Lane count and load

At most three build lanes run at once (D3542; D3548 raised two to three,
Matt, 13 Nov 2026: "tune in-flight work to be filling but not overloading
the machine"). The orchestrator reads `uptime` before starting a lane and
holds new lanes while the 5-minute load, the middle of `uptime`'s three
numbers, is above 15 on Speedwell's 10 cores (Matt, 18 Nov 2026: "Let's
update the load limit to 15", raised from 12). Lane builds run 4 compiler
jobs each, from `.claude/worktrees/.cargo/config.toml` (D3554, Matt, 13 Nov
2026: "2x the number of cores feels like we are maybe over
parallelizing"). Moved here from `CLAUDE.md` by D3740.

`task load` prints the 5-minute load and whether a lane may start; `task
load:wait -- 15` waits until it is below 15 (default cap 10 minutes).
Lanes use it before their first build rather than writing their own
loop: `sysctl -n vm.loadavg` starts with `{`, and two hand-written loops
read the wrong field (SW-7034).

**Quiet windows for timing** (SW-7511). A lane that needs the machine quiet
for a few minutes books a window with `dev/quiet`, rather than asking by
message (a message reaches a lane only between tool calls):

```
dev/quiet ask SW-N 5                  # book; refused while another lane has one
dev/quiet run SW-N -- COMMAND...      # wait for quiet, open the window, run, close
dev/quiet check                       # exit 75 and whose, or 0 and silent
dev/quiet wait [MAX-MINUTES]          # until `check` passes
```

`run` waits until no cargo, rustc, nextest, `stitchwort` or build-output
process of this user (editors' `stitchwort lsp` aside) has used much
processor for 20 seconds, and gives up after 5 minutes with a list. While a
window is booked or open, `task build`, `build:base`, `test:one`,
`test:lane`, `test:affected`, `test:guards`, `test:example`, `test:hashes`,
`snap:hashes` and the tasks depending on them wait, saying so;
`QUIET_WINDOW=1`, which `run` sets for COMMAND, skips that. Raw `cargo` and
`stitchwort` commands are not held back: run `dev/quiet check` first. A
window closes when its processes die, or its minutes plus five after it was
booked (counted afresh when `run` starts and when the window opens). The
state is in the clone's common git folder, so all its worktrees share it; a
scratch clone or another user does not. `dev/quiet` signals nothing: killed
on its own, it keeps the window until COMMAND ends.

### Reporting to Matt

**Proposals.** For a proposal or D question, three short labelled parts:
**The problem** (what the user does, what happens, and why, in everyday
words), **The change** (what the code will do differently, a sentence or
two), **What it should do** (the effect, with numbers, saying measured or
estimated). Then at most a short "not known yet". Define internal terms or
avoid them; tables come after those parts, if at all. Open a lane proposal
with one line of impact: which real programs or workflows change, by how
much, and whether that's measured. If it's a guess, propose a cheap
measurement first. Matt asked for this after two explanations led with
context, tables and internal terms (4 Nov 2026: "say what the problem is,
and ... what you're proposing the change is, and what you expect the change
to do"), and declined a mechanism-first proposal whose benefit was only
inferred (D2282, 3 Nov 2026).

**Tickets and epics.** Every SW number gets a few-word hint in brackets,
every mention, even one repeated in the same message: "SW-1421 (day 8's
lookup lemmas into std)" (Matt, 5 Nov 2026: "I can't remember what that
is"). Tables of running or finished work have an Epic column, and prose
names the epic once per group of tickets, by its title in
`board/epics.json`, not its id. Status replies ("aw", "where are we") go by
epic, a line or two each (D2517). A summary of a run is organised by the
items Matt asked for, under his names for them ("partial lambdas", "AoC
cleanup"), each with its status first (done, partly, not started); check
every item against the board before saying it wasn't done (5 Nov 2026,
when finished work under ticket names read as not started).

**Active work.** "aw" means a table with one row for every lane running:
the board's `doing` tickets, background agents, DeepSeek runs and
Overmind's jobs. Every table of running work, not only for "aw", has these
seven columns (Matt, 2 and 7 Nov 2026), with nothing around it beyond what's
needed:

| Column | What goes in it |
|---|---|
| Ticket | SW-N with its hint |
| Epic | the epic's title |
| Machine | **Speedwell** (this Mac) or **Overmind** (the soak laptop): "Overmind isn't a model, it's a computer" |
| Model | Opus, Sonnet or DeepSeek; "DeepSeek, then an Opus review" when a review is part of the lane |
| Paper | ✓ for a paper lane (no builds or tests), empty otherwise (Matt, 7 Nov 2026) |
| Running for | measured fresh each time: `ps -o etime=` on a DeepSeek run's opencode process; an agent's launch time, or its worktree's creation (`/usr/bin/stat -f '%SB' -t '%H:%M' .claude/worktrees/SW-N`); an Overmind job's sending time |
| Summary | one sentence |

**Decisions.** The D questions that are Matt's are direction, scope, a
design's end state, trade-offs he can judge (speed against safety, what
ships, what the language does), user-visible language, trust and process.
Sequencing and implementation details inside an approved design, and
technical soundness details inside an approved kernel design, are the
orchestrator's: he has answered such questions "not sure, you decide"
(D2243), "happy to go with your recommendation" (D2260) and "above my pay
grade" (D2352-D2355, 4 Nov 2026). Bring him the user-visible consequence
instead of the mechanism. Record each such call on its ticket as "the
orchestrator's call" and mention it in a line so he can object. Review and
design lanes produce questions faster than he can answer them (about 150 on
7 Nov 2026: "I can't possibly review 80 decisions. Come on."), so take every
reversible, low-risk or within-a-direction question as recommended. The
ones that are his go on the decisions page together, as soon as the paper
or lane that raised them lands, unless one depends heavily on another's
answer (Matt, 4 Dec 2026: "The point of the decisions page is to give all
decisions at once, unless they are very dependent"); in chat, say only how
many are new. Never
block a lane on a minor call, overnight least of all (4 Nov 2026: "I'd hate
to wake up and discover that you blocked on a minor decision").

**Time.** Before quoting how long a job takes, look it up (a previous run's
log, nextest's timings, `time` on a small run) and allow for the load of
running lanes. If you can't, say so: "I don't know; probably N, I'll stop it
at 2N". Set the stop point up front and keep it. Matt agrees to low-value
work on the strength of the estimate (5 Nov 2026: a "two-minute" baseline
re-record was still running at 25 min).

**Instructions in context.** An instruction usually fits the situation it
was given in (that night, that lane, that file). Unless Matt says "always",
"from now on" or "put it in CLAUDE.md", ask once before keeping it as a
standing rule, and when writing it down, record its context (5 Nov 2026,
after a one-night usage limit was quoted back as a rule: "when I tell you
something, it's probably contextual"). There is no standing usage cap; ask
if usage looks like it matters.

### Keeping the agent list honest

Claude Code keeps listing subagents after they finish. Matt doesn't want to
see zombies (3 Nov 2026), and they make the active-work table wrong:

- Run `ListAgents` after each merge or dropped lane, after a verifier
  reports, after a context compaction, and before any status table. Compare
  it with `board/board list --status doing`: a `doing` ticket with a worktree and
  no agent is a lane that was set up and never launched (SW-1754 sat an
  hour that way).
- `TaskStop` every agent whose result has been acted on (merged, dropped or
  superseded), at once, including those that reported "waiting on its own
  background work", and every background watcher whose job is done. After
  a compaction, stop every completed agent, not only the ones remembered.
- Match an agent's status line by its elapsed time and tokens against each
  agent's usage report, not by its activity text.
- Never stop a lane or verifier still awaited; if one looks stalled, check
  its worktree's commits or message it first. Mention what was closed in a
  line.

### Overmind, the soak laptop

Overmind is Matt's old laptop: NixOS, x86_64, an i7-6700HQ (8 threads),
15 GiB RAM. It runs Overmind's rolling broad check of each pushed commit
(the quick tier and the whole-AoC and roguelike `check --no-cache`), and
long fuzz and soak runs (SW-2100's `dev/soak/run`). Its Claude Code session
shows in `ListAgents` as `overmind`
(Remote Control): `SendMessage` reaches it, and it answers with
`SendMessage` to "Stitchwort Orchestrator". It runs Matt's default model
(Opus as of 7 Nov 2026). Its checkout, `~/repos/mdr/stitchwort`, pulls from
GitHub, so it sees only what has been pushed; the orchestrator pushes after each
verified batch (see "The test tiers").

First soak report (7 Nov 2026): whole-AoC `check --no-cache` 134 s against
65 s on Speedwell (about 2x slower; std's cold check about 4x); an
incremental CLI build 2 min 10 s; 100k syntax fuzz cases 4 s; 2,000 elab
fuzz cases 40 min. The elab fuzzer got faster after SW-3705 and SW-3707 (the
shared standard-library check cache and the watchdog): on 26 Nov 2026, 1,000
cases took 170 s and 5,000 about 15 min on an Overmind-class machine. Quirks:
no `/usr/bin/time` (use Nix's `time`); the binary is at
`target/x86_64-unknown-linux-musl/release/stitchwort`; it has a desktop
session and an existing checkout, so it isn't a clean machine; its Claude
Code moves commands into the background after 10 min; the 16 GB fuzz memory
cap is more than its RAM, but `dev/memguard` lowers it to three quarters of
the machine's memory (about 11.6 GB here; SW-2413).

### How a proof lane finishes

A lane that adds or changes theorems (AoC proofs, the roguelike's, std's)
follows [proving-guide.md](proving-guide.md) while it works (§7 there is
what its report says), and runs `stitchwort audit` on the namespaces it touched before it reports
(SW-912, D2040), from the project folder: `stitchwort audit
Aoc.Year2024.Day06`, `stitchwort audit Rogue.Proofs`, or `stitchwort audit
Std.List` for std ([syntax.md](syntax.md#auditing-theorems-stitchwort-audit)).

- A failure (`✗`: an axiom beyond the allowed ones, an unfinished theorem,
  or a counterexample) is fixed before reporting, or listed under "Not
  proved".
- A warning (`!`: hypotheses no input satisfied) is read. If the
  hypotheses really contradict each other, the theorem proves nothing:
  fix its statement, or say so in the report. If they are only narrow (a
  monster at exactly the given cell), say so in a line.
- The report quotes the summary line (`audited N theorems: …`, or
  `audited N theorems and M generated lemmas: …` when the compiler
  generated lemmas too).

**At merge** (D2043, Matt, 30 October 2026; trimmed by D2441, 5 Nov 2026): a proof lane's touched namespaces are audited with the search (`task audit:touched -- Aoc.Year2024.Day06`) before it is merged. It isn't inside `task test:quick`, whose 90 s budget the search would break.
