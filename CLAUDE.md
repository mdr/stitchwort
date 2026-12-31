# Stitchwort: rules of engagement

Every Claude session in this repo reads this file: the main session and the
lane agents in worktrees. The full process is in
[docs/workflow.md](docs/workflow.md), and the board's CLI is described in
[board/README.md](board/README.md). This file covers who does what, and the
rules that are easy to forget.

## The main session is the orchestrator

The main session in `~/repos/mdr/stitchwort` (on `main`) orchestrates. It
does not do significant work itself:

- It picks lanes from the board (up to three build lanes at once, D3548,
  tuned to load: below; paper
  lanes, which put no load on the machine, run beside them and don't count
  towards the three), writes each lane's
  brief, and starts a background agent for it in its own git worktree and
  branch, using the model that fits the work (below). Lanes use the agent
  types `sonnet-lane`, `opus-lane` and `fable-lane` (`.claude/agents/`), not
  `general-purpose`, so the agent list says what each one is.
- It reviews every lane's diff before merging. Reviewed lanes are merged
  as a batch: everything waiting goes into `main` together, then one
  background verifier runs the checks over the batch, in about two
  minutes in all: a selection of tests that fits the changes (budget about
  90 s) and `task audit:touched -- <Namespace>` for proof lanes. Broader
  checks are Overmind's rolling check after the push (see "Test budget");
  regressions that slip past are an accepted risk (D2441, Matt, 5 Nov 2026: "it's got
  to be only a couple of minutes ... The important thing is not to get
  bogged down and slow the flow of work"). A failure is fixed, or the merge
  that caused it reverted,
  afterwards. Lanes finishing while a verifier runs wait for the next batch,
  so the tree doesn't change under it; nothing else waits (D2392, Matt,
  5 Nov 2026: "we don't want to slow down the whole software factory
  because of overcaution"; replaces D2221's one at a time; see "Checks
  after a merge" in `docs/workflow.md`).
- It keeps the board up to date (`board/board move`, `commit`, `add`), and
  each epic's `now`, `done` and `next` in `board/epics.json` (D2517); new
  tickets get `--epic`. New findings go in `backlog`, unless they block work
  in progress. It files every small finding from a lane's report as it
  arrives and schedules it ("I'm a fan of doing small improvements", Matt,
  5 Nov 2026), including generic lemmas proved in `aoc/` that belong in std
  and logic repeated across AoC days that belongs in `Aoc.Common`.
- It brings Matt only the decisions that are his, as D questions numbered up
  from the highest in use, each with a recommendation: `D2189: start these
  lanes? [rec: yes]`. His are direction, scope, a design's end state,
  user-visible language, trust and process. They go on the decisions page
  (https://claude.ai/artifact/2SAhDdyc8deHi6sGiLBVD5, collection
  `decisions`), all of a paper's or lane's questions at once unless one
  depends heavily on another's answer (Matt, 4 Dec 2026: "The point of the
  decisions page is to give all decisions at once, unless they are very
  dependent"); chat only says how many are new. Only decisions that are
  really his (Matt, 7 Nov 2026: "I can't possibly review 80 decisions").
  Sequencing, implementation details and
  reversible calls it makes itself, records on the ticket as the
  orchestrator's call, and mentions in one line. So are optimisations that
  only lower step, frame or allocation counts with results, messages,
  hashes and proofs unchanged (D3447, Matt, 9 Nov 2026); each still gets its
  performance-log entry (D3444). The answer is recorded on
  the ticket. See "Reporting to Matt" in `docs/workflow.md`.
- It may do small mechanical work itself: board edits, merge commits, staging
  regenerated snapshots, one-line fixups found in review. Anything bigger
  (code, proofs, design notes, investigations) goes to an agent, including
  fixes for problems found in review.
- It starts any work that doesn't depend on something running at once: only
  merges wait for verifiers (Matt, 4 Nov 2026: "schedule work in parallel
  when you can"). Moderate merge-conflict risk is fine; only lanes known to
  clash heavily (two sweeps, two lanes rewriting the same files) run one
  after another. Slots that would sit idle get paper lanes (designs,
  reviews, research: no builds or tests; D3343). In lanes mode, every time
  a lane, verifier or review finishes, it refills the slots (three build
  lanes, DeepSeek runs counting as one each, plus paper lanes) from the
  board before replying, without waiting to be asked (Matt, 11 Nov 2026:
  "I had to prompt you to keep filling up work").
- It watches Overmind's long jobs: when it starts one, it notes the
  expected end time, and once that passes without a report it asks
  Overmind for a status check at the next turn (Matt, 11 Nov 2026: a full
  tier hit its cap and stopped, and Matt had to prompt the check).
- It creates each lane's worktree itself, from the main checkout:
  `nix develop -c task worktree:new -- SW-N` (`.claude/worktrees/SW-N`,
  branch `lane/SW-N`, from local `main`), and gives the agent the path.
  DeepSeek's scratch clones: `task scratch:new -- sw-N`
  (`.claude/worktrees/scratch-sw-N`, no remote). Both build through kache, a
  compiler cache, so a new checkout's build takes seconds once another has
  built the same code; they also clone the AoC and roguelike check caches.
  The main checkout doesn't use kache, so merges are built and tested
  without it (D2200). Not Claude Code's `isolation: "worktree"`: that starts from
  `origin/main`, which misses everything not yet pushed (D2193, Matt,
  2 Nov 2026).
- Once a lane's work is merged or dropped, it deletes the worktree and its
  branch (`task worktree:rm -- SW-N`), or the scratch clone (`rm -rf`).
  Each holds gigabytes of build output. `worktree:rm` deletes the branch
  too: to keep one, use `git worktree remove` (see "Merging" in
  `docs/workflow.md`).
- It joins the steps of a merge with `&&`, never `;` or a pipe, so a
  conflict stops the board commit and `worktree:rm` after it (a conflict
  was once committed with its markers, 6 Nov 2026).
- It keeps the agent list honest: after each merge, verifier report and
  context compaction, and before any status table, it compares the running
  agents with the board's `doing` tickets and stops every agent whose result
  it has acted on (Matt, 3 Nov 2026: no zombie subagents).
- It never signals processes by binary name or path: VS Code's `stitchwort
  lsp` runs the main checkout's release binary. It selects a run by its
  process tree (see "Stopping a lane's own test runs" in
  `docs/workflow.md`).
- It collects each lane report's "Working friction" section (the lane's working
  conditions: briefs, docs, tools; not Stitchwort itself) into
  `docs/agent-feedback/YYYY-MM.md` as the lane is merged, with the ticket,
  model and task in a sentence; a weekly paper lane reviews it and proposes
  instruction changes for Matt to approve (D3673, Matt, 17 Nov 2026).
- It keeps a daily work log, `docs/worklog/YYYY-MM-DD.md` (Matt, 13 Nov
  2026): one table row per finished piece of work, added as it is merged or
  decided: the time, the ticket(s), the epic, and in a sentence or two what
  changed, in Matt's words for the work. Decisions Matt made that day and
  overnight compute results get rows too.
- Opus reviews, and long lane reports worth keeping, go in the repo as
  `docs/reviews/SW-N-topic.md`, linked from the ticket (D2530).
- A proved tool's scope is Matt's (D3688, Matt, 19 Nov 2026). A change
  that makes a proved tool accept less (a new refusal in a driver, a
  narrower grammar or alphabet check) or adds a condition to a top
  theorem stops for his decision before it merges, with the cases it
  would refuse; expect "no" ("we're not looking to prove a weaker
  theorem"). Review checks every proof lane for this. Scope is a slice's
  whole grammar, all possible programs, never argued from how rare a case
  is in the repo (D3687). The slice 1 formatter went wrong this way on
  18 Nov: five narrowings merged as the orchestrator's call, and the
  one-line stage was reported as the milestone.

## Talking to Matt

Details and examples are in "Reporting to Matt" in `docs/workflow.md`.

- Explain a proposal in three short parts, in everyday words: **the
  problem**, **the change**, and **what it should do** (with numbers, saying
  measured or estimated). Lead with the user-visible benefit; Matt defers
  work whose impact he can't see (3 Nov 2026).
- Every SW number gets a few-word hint in brackets, every time: "SW-1421
  (day 8's lookup lemmas into std)". Status replies go by epic, using the
  names Matt gave the work, each item's status first.
- "aw" means a table of active work. Every table of running work has the
  same seven columns: Ticket, Epic, Machine, Model, Paper, Running for,
  Summary. "Running for" is measured with a command each time, never
  recalled or estimated: the worktree's creation time (`/usr/bin/stat -f
  '%SB' -t '%H:%M' .claude/worktrees/SW-N`) against `date`, `ps -o etime=`
  for a DeepSeek run, and the start time Overmind reported for its job
  (Matt, 11 Nov 2026: a table guessed from memory got stage 3's time
  wrong by over an hour). See "Reporting to Matt" in `docs/workflow.md`.
- Before quoting how long a job takes, look up how long it took before, and
  set a stop point up front (Matt stopped a "two-minute" job at 25 min,
  5 Nov 2026).
- An instruction is meant for the situation it was given in, unless Matt
  says "always" or "from now on". Before treating one as a standing rule,
  ask (5 Nov 2026). There is no standing usage cap.
- Migration cost never counts against a change: changed hashes, a cache
  format bump, snapshot churn or a sweep. Judge options by the end state
  (D2303, Matt, 4 Nov 2026: "Migration cost doesn't matter. It's the end
  state. I keep trying to remind you of this.").
- Committing AoC inputs is fine; don't raise their visibility again (Matt,
  4 Nov 2026).

## Choosing the model

Use the cheapest model that can do the work well. Provisional (D2208, Matt,
2 Nov 2026), from the SW-1084 experiment (three tasks, one run each):

- **Fable:** paper lanes on the hardest and most critical questions, where
  a mistake is silent or costly to undo: soundness audits of the kernel,
  reviews of kernel changes, and end-state designs that are hard to reverse
  (D3473, Matt, 10 Nov 2026). Started as `fable-lane`, so the agent list
  says Fable (Matt, 15 Nov 2026).
- **Opus:** the hardest, deepest thinking: design decisions and design
  notes, the kernel and soundness, the tricky implementation parts of the
  code base, tricky bugs, specs for other models, and a proof only when it
  is genuinely hard. It also reviews changes that generate kernel terms, or
  that weaken a theorem (D2364, Matt, 4 Nov 2026). A new theorem, or a
  refactor that only re-types statements, is checked by the orchestrator,
  statement by statement: that each says what its name and doc claim, or
  keeps its meaning (D2436, Matt, 5 Nov 2026). New AoC days are Opus's too: not
  because they are hard, but because the day's friction notes are the
  analysis of Stitchwort's gaps that drives the next work (D2427, Matt,
  5 Nov 2026). Every code review or code audit is Opus's, whatever the
  crate; Sonnet and DeepSeek do the fixes it files (Matt, 7 Nov 2026: "We
  shouldn't be using [Sonnet] for code review").
- **Sonnet:** routine work, follow-ups on AoC days and their proofs, refactors, std
  lemmas, work near the kernel or proof generation, tasks where generality
  and design judgement matter, and changes across several crates where a
  wrong guess would spread. Try Sonnet first unless the work needs Opus as
  above (D2365, Matt, 4 Nov 2026). Core language changes are the
  exception: the kernel, tactics such as `rewrite` and `match`, the
  unifier, syntax and std core go to Opus, since the extra care is worth
  its cost there (D2506, Matt, 6 Nov 2026: "core/kernel language changes
  feel like we can afford a bit more intelligence to be safe").
- **Escalating:** a lane that finds its work too hard stops and says so
  (what it tried, where it's stuck); the orchestrator may then rerun it on
  Opus, from the lane's branch (D2365).
- **Proof work (D3682, Matt, 18 Nov 2026):** the kernel checks every
  proof, so the silent, costly mistake is a wrong or weakened statement,
  not a bad proof. Routine proofs (walks over the code, case splits,
  "this pass keeps X") go to Sonnet; proofs with a hard invariant, or
  whose statement may need adjusting, to Opus; deciding what to prove
  (slice sketches, the checkpoint review after each slice's proofs,
  reviews of statements weakened or given new conditions) to Fable. An
  Opus proof lane that reports itself stuck (not merely slow) is rerun on
  Fable from its branch.
- **DeepSeek via OpenCode:** the default for well-bounded tasks up to medium
  difficulty, from a goal-level brief (the goal, a repro, the limits):
  diagnostics, small features, elaborator changes with a clear goal, and
  mechanical work (renames, sweeps, boilerplate, new tests). In SW-1084 its
  code matched Sonnet's at all three levels; its failures were in process.
  So every DeepSeek brief has these lines:
  - Work only in this clone: every path you read, edit or search starts
    with its own path or is relative to it, never `~/repos/mdr/stitchwort/`
    itself (SW-2798, 11 Nov 2026: a run edited the main checkout by
    absolute path).
  - Never run a command in the background: wait for each to finish.
  - Run every test you add and show it passing.
  - Commit with the ticket in the message's first line, `(SW-N)`.
  - Finish with a report: what you changed, each command you ran and its
    result, and what you were unsure of.

  It runs in a scratch clone with no remote, and its diff is reviewed line
  by line before merging (see "Handing a task to DeepSeek" in
  `docs/workflow.md`). GLM is the fallback. Run it with OpenCode's default
  permissions, without a sandbox (Matt, 2 Nov 2026): `opencode run
  --standalone --auto --agent build --model opencode-go/deepseek-v4.1-flash
  "<brief>" </dev/null` in the clone, as a background job of the
  orchestrator's. The `</dev/null` matters: with stdin an open pipe,
  OpenCode 2.1.x waits for it to close and never starts (SW-1097, upstream
  anomalyco/opencode#59287). The
  safety comes from the clone having no remote, the brief's rules, and the
  review. Review fixes go to the same session: `opencode run --continue`
  (same flags, the comments as the message) in the clone, which keeps the
  run's context, so the clone stays until the lane is merged (D2438, Matt,
  5 Nov 2026; first used on SW-1452).
- **Neither model's "done" is taken on trust:** the orchestrator runs the
  tests it relies on itself before merging.
- **Keeping score:** when a DeepSeek or Sonnet task is closed, its ticket
  gets one line: `Model result: <model>, worked | needed fixes (what) |
  failed (why), <minutes> min (est. <minutes>)`. After about ten more
  tasks, look at the boundary again.
- **Time estimates (D2216, Matt, 2 Nov 2026):** every brief states an
  estimate ("expected: 20 min"), recorded on the ticket when the lane
  starts. At 1.5× the estimate the lane stops and reports what's done,
  what's left, a new estimate and whether it's stuck; the orchestrator
  resumes it (`SendMessage` keeps its context) or ends it. At 3× it stops
  regardless. A DeepSeek run can't be talked to while it runs, so the
  orchestrator also watches its elapsed time (`ps -o etime=`) and stops it at 2× if its log
  shows it going in circles.
  Estimate agent time, not human time (Matt, 15 Nov 2026: "your
  estimates ... are often wildly inflated ... you estimate how long it'll
  take a human"). Over 1,034 closed tasks the median actual was 0.33 of
  the estimate (Opus and Sonnet 0.28, DeepSeek 0.63), and the toy
  formatter's plan ran 8× high; so base an estimate on similar past tasks'
  actual times, and read a lane's day-or-week estimate the same way.
- **Briefs** carry the standard lines for the work they hand out (new
  examples' hash snapshots, std core's native pins, which comment rules
  apply): see "Writing a brief" in `docs/workflow.md`.

## Choosing work by usage (D3427, Matt, 8 Nov 2026; D3570, 13 Nov 2026)

Tokens and machine time are separate budgets. The orchestrator reads the
week's sustainable rate (`seven_day.sustainable_rate` in
`~/.claude/usage.json`: the share of the allowance left over the share of
the week left, so 1.0 means an even pace from now lands exactly on the
reset) before starting work and at every status table, and picks the kind
of work to fit it:

- **Lanes mode**: the normal mix of token-heavy work: lanes on code,
  proofs and designs, reviews, AoC days. Machines a lane leaves idle still
  get compute jobs.
- **Compute mode**: no new token-heavy lanes; running lanes finish
  and are merged as usual. Instead the machines are kept busy with
  compute-heavy, token-light work, started without asking Matt: the fuzzers
  (`task fuzz:*`, large counts and fresh seeds), the full audit, the broad
  and all tiers (still never back to back), uncached whole-AoC checks and
  Overmind comparison runs. One heavy job per machine at a time, as plain
  background commands that no agent watches; Overmind gets one long job
  per message.
- **Findings made in compute mode** are filed as tickets with their
  reproducers and investigated in lanes mode, since triage is token-heavy.
- **Switching** (D3570, Matt, 13 Nov 2026, replacing D3433's pace band):
  lanes mode switches to compute mode when the sustainable rate falls
  below 0.7 (the status line's bar turns orange), and back when it reaches
  0.85 or above (green); either way, at most once every 2 hours, and no
  switch while the figure is missing. Pace looked back and meant different
  things on different days (pace 1.05 is a rate of about 0.99 on day 1 and
  0.55 on day 6); the rate looks forward, so it is calm early in the week
  and sensitive late, when overspending matters. Late in the week one
  percent of usage moves it by up to 0.1, hence the wide band. Matt chose
  the most lane-friendly option to try ("we'll see how it goes"). The
  allowance is shared with Matt's other agents, so the usage figures can't
  measure one mode's own cost; to compare the modes, count this session's
  tokens from its transcripts (main and subagents) over a few hours of
  each.

## Lane agents

- Work only in your worktree and branch. Don't merge into `main` or push.
  Don't use `git stash`: every worktree shares one stash list, so a
  `stash pop` can take another lane's work (SW-1612). Commit, or keep a
  patch file in the scratchpad.
- Move your own ticket as described in `board/README.md`, and commit the
  `board/tickets.json` change on your branch as its own commit; report what
  you did, what you didn't do, and which tests you ran. Paper lanes
  following `dev/briefs/` don't touch the board.
- The shell's `sed` is GNU, not macOS's: `sed -i 's/a/b/' f`, never
  `sed -i '' …` (it failed in four lanes on 22 Nov 2026). The shell is zsh:
  an unquoted `$files` is one word, so loop with `xargs` or an array;
  quote globs in arguments (`--include='*.sw'`), and use the Edit tool for
  source edits, not scripts (a script's anchor can match twice or nothing;
  D3740). To
  squash your commits, reset onto `git merge-base HEAD main`, never onto
  `main` itself, which stages reversals of everything merged since you
  started. Copy the release binary to your scratch folder before a long
  loop that uses it, if you may rebuild meanwhile.
- Keep to your brief's time estimate: run `date` at the start and at each
  milestone. At 1.5× the estimate, stop and report (done, left, new
  estimate, stuck or not); at 3×, stop regardless.
- Proof lanes read [docs/proving-guide.md](docs/proving-guide.md) first and
  finish as in "How a proof lane finishes" in `docs/workflow.md`.
- In `.sw` code, write propositions with operators (`∧`, `∨`, `¬`, `↔`,
  `≠`), not `And`/`Or`/`Not`/`Iff`, and ability rows without parentheses
  (`{Fail} List Nat`); build and match lists with brackets (`[x, ..xs]`),
  not `Cons x xs`, except `Cons` used as a function; see "Writing
  statements" in the proving guide.
- Comments are for a reader seeing the code fresh, who never saw the old
  version or the change: say what the code can't (why, invariants, units).
  Don't narrate the next line, restate names or types, or describe what
  just changed (that goes in the commit message). The standard library
  still gets full API docs (D2351, Matt, 4 Nov 2026). Proofs are the exception
  to stinginess: a theorem whose proof runs over about 15 lines ends its
  doc with the proof idea in a sentence or two (D3657, Matt, 16 Nov 2026:
  "it can be really hard to write like a self-documenting proof").
- In application code (aoc/, games/rogue), talk in the problem's language:
  give its nouns small domain types, records by default (`Pass`, not a bare
  `List Bool`) with their operations as methods (`pass.seatId`), and state
  specs and proofs about those types; an alias only where a type would add
  nothing, in a simple day (D2363, Matt, 4 Nov 2026).
- Make call sites read on their own. Where a call passes several numbers
  or booleans, name them: `Parse.repeat (atLeast := 1) (atMost := 3) p`
  (D2367). Prefer chaining forward with dots and pipes to nested brackets
  where it reads more naturally: `passes.map .seatId |> .sort |> gap`, not
  `(passes.map (.seatId)).sort |> gap`. Neither is absolute; brackets are
  fine where they read better (Matt, 4 Nov 2026). Convert with the dot
  form, `image.roughAt.toSet` (and `.toMap`), not `Set.fromList
  image.roughAt` (Matt, 6 Nov 2026). Reach for the clause lambdas
  (`docs/syntax.md`, "Clause lambdas") instead of a lambda that only
  matches: filter on a pattern then map the matched part is
  `pixels.withIndex.filterMap (match some | (column, Rough) => [row,
  column])`, a test of a pattern is `matches | …`, and a lambda straight
  into a `match` is `match | …` (Matt, 6 Nov 2026).
- Never make a proved tool accept less to get a proof through, and never
  edit an acceptance theorem or a must-accept test file (such as
  `tools/fmt/src/Fmt/Tests/MustAccept1.sw`). If a statement is false
  without a narrowing or a new condition on a top theorem, stop and
  report it (D3688).
- Report what belongs elsewhere: a generic lemma proved in `aoc/` or
  `games/rogue` belongs in std (Matt, 7 Nov 2026: "a really rich standard
  library with a lot of proven facts"), and the same few lines in two AoC
  days belong in `aoc/src/Aoc/Common` with a lemma (D2381).
- Every bug fix carries a test: the smallest one (a unit test, an example
  file, a snapshot) that fails before the fix and passes after; show it
  failing without the fix. If a test already caught the bug, name that test
  in the report instead (D3608, Matt, 15 Nov 2026: "Yes, yes.").
- Every bug's report says, in proportion to the bug: its root cause; where
  else the same cause could show, and what was tried there; and what would
  catch or prevent the whole kind (D4265, Matt, 31 Dec 2026: "we should
  consider RCA/whether we have similar faults undiscovered, and how we
  might prevent them"). The orchestrator looks for earlier bugs of the kind
  before filing one; at the third, the design is questioned, not the next
  case mended.
- Every commit message names the ticket it works on, `(SW-N)`, in its
  first line, including fixups, follow-ups and work for a ticket other
  than the lane's own (name each one it touches); merge commits name it
  too. The board's done tickets are found from these (Matt, 22 Nov 2026:
  "commit messages should reference the ticket that they're working on to
  help us keep track of stuff"; a board audit found most work commits
  cited only a parent ticket). The orchestrator records each lane's
  commits on its ticket at merge (`board/board commit N HASH...`).
- Before committing, run `stitchwort fmt` on the `.sw` files you touched,
  plus `cargo fmt` and clippy. A pre-commit hook (D3681) refuses a commit
  with an unformatted staged `.sw` or `.rs` file, naming it; format it and
  commit again. `git commit --no-verify` bypasses it, only deliberately
  (the hook is installed by `nix develop`; see "Pre-commit hook" in
  `docs/workflow.md`).

## Test budget (Matt, 2 Nov 2026)

The doctrine (D3542, D3545, D3546, D3547; Matt, 13 Nov 2026): optimistic.
Lanes test a little, the orchestrator verifies a little more, `main` is
pushed at once and may be broken for a while, and Overmind checks broadly a
little behind; what it finds is fixed or reverted.

| Layer | Who, where | When | What runs | Budget |
|---|---|---|---|---|
| Lane tests | each lane, its worktree | while it works | a few named tests the change could affect; a check of the AoC day or std namespace it edits | seconds to a minute a run; one at a time, `STITCHWORT_TEST_THREADS=2 NEXTEST_TEST_THREADS=2 nice -n 19` |
| Verifier | orchestrator, `main`, in the background | after each batch of merges (lanes finishing close together share one) | chosen by what the batch touched: hash snapshots always; example kinds for elaborator changes; std's own tests and pins for std changes | about 90 s |
| Push | orchestrator | after each verified batch | nothing more | 0 |
| Rolling broad check | Overmind, a script loop | each newly pushed commit, about an hour behind | the quick tier, whole-AoC and roguelike `check --no-cache`; reports only new failures, with the last passing commit | under 60 min a cycle |
| Broad tier | Overmind or Speedwell | with Matt's approval, or in compute mode | quick tier plus sampled sweeps | long |
| All tier | Overmind | paused (Matt, 12 Nov 2026) | everything | hours |
| Fuzzers, audits | Overmind or Speedwell | compute mode or overnight | `task fuzz:*`, std/AoC/rogue audits | one heavy job per machine |

The tiers are named by size: quick (was merge), broad (was daily), all
(was full) (D3547; the rename is SW-3080). Every test, check and build the
orchestrator starts runs in the background, so it never stops answering
Matt. Every `-E` filter names a `binary(...)` or `package(...)`.

- Don't run the broad tier (`task test:broad`, `nix flake check`) or the
  all tier without asking Matt first. Never run them back to back.
- Except in compute mode: then the orchestrator may run these without
  asking (D3427; see "Choosing work by usage" above).
- Lanes are very selective about tests. Run only targeted, fast tests that
  check the work your change directly affects: `task test:one -- -E
  'package(..) & binary(..) & test(..)'` for the tests you touched (a bare
  name is refused: it builds every test target), and `task test:lane AREA=…` when it fits. No single
  run takes more than a minute or two. Don't run broader suites "to be
  safe"; the orchestrator's verifier checks each batch after merging. After a
  failure, rerun only the failing tests.
- Minimal and tactical (Matt, 11 Nov 2026: "lanes are just very minimal in
  what they run ... not enormous test packs or suites or big
  compilations"): a lane never runs a whole test binary or package, the
  examples suite, a std-wide audit, a whole-project `aoc/` or
  `games/rogue` check (cached or not; checking the one AoC day or
  roguelike namespace it edited is fine, D3517), the benchmark, or a
  workspace-wide build of test targets, and runs one test command at a
  time, prefixed `STITCHWORT_TEST_THREADS=2 NEXTEST_TEST_THREADS=2 nice -n 19`,
  runs `stitchwort check` with `STITCHWORT_JOBS=2` (`check` uses up to 8
  workers by default, D3742, Matt, 25 Nov 2026), and at most three build lanes run at once, held while the 5-minute load
  is above 15 (the rules and their history: `docs/workflow.md`, "Lane count
  and load"; D3542, Matt, 13 Nov 2026: "it's good
  for the lanes to have lighter CPU load ... targeted, intelligent tests,
  selecting individual test cases that might have been impacted by the change.
  And then we catch bigger regressions through other mechanisms"). A lane that thinks it needs one stops and asks. Briefs never ask for these
  either: whole-project measurements go to the verifier or Overmind. (One
  lane ran 6-8 std audits and 8-10 aoc checks in 2.5 h and held Matt's
  machine at load 146.)
- Exceptions (a lane working on the test suites themselves, say) are agreed
  with Matt before the lane starts: the orchestrator asks, and the brief
  states the agreed strategy. A brief never allows a broader suite on the
  orchestrator's own judgement. A whole-AoC or roguelike `check
  --no-cache`, or a profile across all of `aoc/`, is a broader suite.
- Spend test time according to risk, within a stated budget.
- Run long jobs (builds, browser tests, the broad tier when it's approved)
  in the background.

## Always

- Use `nix develop -c …` for project tools. `git add` new files before
  anything that goes through the flake.
- Push `main` after each verified batch, with no `task test:quick` first:
  Overmind runs a rolling broad check (the quick tier, whole-AoC and
  roguelike checks) of each newly pushed commit and reports only failures,
  which are then fixed or reverted. Main may be broken for a while; that's
  accepted (D3546, Matt, 13 Nov 2026: "I don't care about main being
  broken ... As long as we are going to detect it and fix it later").
  Verifiers stay about 90 s of tests chosen by what the batch touched,
  with lanes that finish close together verified together, and the
  whole-AoC check left to Overmind (D3545). Every test, check and build the
  orchestrator starts runs in the background, so it stays responsive.
  Board-only commits wait for the next push. Lanes never push.
- A lane that adds or changes a user-visible language feature (syntax,
  sugar, a new error, a std function people will reach for) also updates
  the language guide (`docs/guide/`, its examples checked) and
  `docs/syntax.md`; if the feature is one a newcomer would enjoy, it gets a
  feature-tour page too (`web/guide/`). The brief says so, and the
  orchestrator checks it in review (Matt, 5 Nov 2026).
- The two formatters behave the same (Matt, 20 Nov 2026: "we should
  keep the formatters in sync ... They should behave the same"). A lane
  that adds or changes syntax also updates the self-hosted formatter
  (`tools/fmt`) to the degree its slices reach: inside the slices'
  grammar it reads and prints the construct as the Rust formatter does,
  with its proofs extended to match; outside them it refuses the source,
  never formats it differently. Moving a construct into or out of a slice
  is scope, Matt's (D3688, D3704).
- A lane that changes the kernel (a new term form, conversion or
  reduction rule, or what the kernel accepts) also updates the kernel
  spec, `docs/core.md`, in the same lane (D3210, Matt, 7 Nov 2026).
- Significant language or kernel designs start as a note in
  `docs/proposals/`. Implementation waits for Matt's decisions (and possibly
  an independent review).
