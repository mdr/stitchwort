# Agent-feedback review, 1-19 Dec 2026 (SW-7347)

Second review of the lane friction log (D3673), after
[SW-3779](SW-3779-agent-feedback-review.md) (17-25 Nov). It covers all of
`docs/agent-feedback/2026-12.md`: 785 entries, 210 of them from 15-19 Dec
and 69 from 19 Dec alone. Of November's tail I read only the last 20 rows
(29-30 Nov); the other 185 rows from 26-30 Nov are not counted here.

How to read the numbers:

- **Entries** are log lines matching a theme's keywords (grep, then read).
  They are within perhaps 20%.
- **Minutes** are estimates: entries times the cost those entries typically
  state. Most entries state none, and a line often holds several items, so
  nothing here is a measured total.
- **Saved per week** assumes a change removes about half of a theme's cost.

## Summary

Three findings matter more than any single proposal.

1. **Writing it down in `docs/testing.md` has stopped working.** Lanes
   keep reporting as "undocumented" things that are there:
   - `STITCHWORT_CACHE_DEBUG` has been in `docs/testing.md` since 25 Nov
     (`85c7327f60`). Six December lanes still found it "only by grep"
     (SW-5820, SW-6372, SW-6751, SW-7017, SW-6533, SW-7315); SW-6751 lost
     about 40 minutes first.
   - `kind(lib)` and "main's binary may be stale" went in on 16 Dec
     (`7b6d730618`, `02fef3b26a`). On 19 Dec three lanes asked for the
     first (SW-7275 twice, SW-7294) and three were sent to a stale binary
     by their briefs (SW-7117, SW-7327, SW-7331).
   - The cause is the page's shape: 628 lines, most of them single bullets
     of 300 to 2,000 characters. A grep returns a screenful (seven entries
     complain) and nobody reads it through. The fix is an index and a
     guard test (T2, T4), not more bullets.
2. **Briefs are still the largest cost, and D3740's rules are not being
   applied.** About 85 entries blame a wrong premise, suspect, name or
   stale ticket; 33 of them are from 15-19 Dec. Rules 1, 2, 4 and 5 already
   forbid each case. A brief skeleton with visible fields (B1) and a tool
   that checks a filter before it is sent (T1) would mechanise them.
3. **Two rules are broken daily because they are unclear or cost too
   much to follow.**
   - "Edit tool only" is broken in 77 entries. Lanes can't tell whether it
     covers scratch files, and the harness's own guidance says the
     opposite (I1).
   - "No `&`" is broken in 47 entries, most often because the lane wanted
     two things at once (a sampler, a second job) and no sanctioned call
     exists (I2, T3).

## 1. Themes, ranked by estimated cost

Typical stated cost per entry is in the "Est. min" column, before the
estimated total.

| # | Theme | Entries (15-19 Dec) | Est. min | Examples |
|---|---|---|---|---|
| 1 | **Brief or ticket premise wrong**: a guessed cause given as fact, a claim relayed from another lane, a stale ticket, a repro that doesn't reproduce | ~85 (33) | 5-15 each, ~650 | "all three suspects in the brief were wrong" (SW-5559, 15 min); "the brief stated my hypothesis as the cause" (SW-7289, 25 min); "ticket named a %match6 not in the committed snapshot" (SW-6882, 25 min); "premise was stale" (SW-1570, SW-6736, SW-7100) |
| 2 | **Debug-print rebuilds**: `eprintln!` plus a 2-3.5 min release build, repeated, where a switch existed or should | ~31 (6) | 8-15 each, ~300 | "~10 rebuild-per-eprintln experiments (~20 min)" (SW-5451); "4-10 min release rebuilds per elab edit (~40 min lost)" (SW-5949); "~8 release rebuilds" (SW-5936, SW-7137) |
| 3 | **Test filters**: a brief's filter matches nothing, names the wrong binary, or matches far too much (42); the first `test:one` builds every target (24) | ~66 (17) | 3-8 each, ~260 | "`check_cache` filter is 167 tests (7.4 min)" (SW-6366), 213 tests, 11.5 min (SW-7080); "tick filter matched nothing" (SW-6802); "the brief's -E examples filter matched nothing" (SW-7316); `search\|cancel\|shutdown` took 326 s (SW-7158) |
| 4 | **"Before" runs**: no sanctioned way to run the base commit for failing-first or a baseline (29); main's release binary named as "before" when it was stale or of unknown commit (11) | ~40 (16) | 3-15 each, ~200 | "main's release … predated SW-7008: ~12 min" (SW-7117); "binary timestamp was out of date (rebuilt 19:30 by a verifier)" (SW-7327); "showing a test failing first without stash meant patch + checkout by hand" (SW-5632, SW-6413); "`--version` has no commit" (SW-6748, SW-6763) |
| 5 | **Background jobs**: `&`, `( … ) &`, `nohup`, `&!` inside a call (47); a reused log's old `DONE` ends a wait at once (11) | ~58 (10) | 2-8 each, ~175 | "completion notices for '( … ) &' jobs meant nothing (3 turns)" (SW-5998); "a reused build log raced a stale DONE line and tested an old binary (8 min)" (SW-6644); "sample-by-PID needs a script with & and wait, which the no-inner-& rule seemed to forbid" (SW-7121) |
| 6 | **Profiling**: no one-command way to sample a check or a short run and read it | ~27 (21) | 5-10 each, ~160 | "sample output needs c++filt -n, third Thread_ block, trailing totals cut" (SW-7323); "truncated stacks needed a tree script (third profile note to need one)" (SW-7335); "4th note to need one" (SW-7334); "`sample` attached by PID misses the first seconds" (SW-7300) |
| 7 | **Load gate**: `task load:wait` is silent, times out in the foreground, gives up at its cap; waits of 4 to 25 min | ~30 (13) | ~145 stated | "load waits ~25 min in all" (SW-6641); "18 min load wait" (SW-6866); "gave up after 5 min at load 17" (SW-7250, SW-7134, SW-7282); "round trips cost ~1 min at load 3" (SW-7321) |
| 8 | **Fresh worktree**: no release binary (31); the first build and the first `test:one` (another profile) take 3 to 12 min that estimates leave out | ~31 (5) | 2-6 each, ~95 | "6 min 45 s build, a third of the lane" (SW-5696); "test:one rebuilt the whole workspace after a release build (~6 min)" (SW-6978) |
| 9 | **Std file form**: `check --std` wants `Nat/Arith.sw`, not a repo path; the lane instructions' own wording misleads | ~45 (1) | 1-5 each, ~90 | "check --std FILE is relative to the std dir (CLAUDE.md wording misleads, 2nd lane today)" (SW-5611); "third lane to hit it" (SW-5200) |
| 10 | **Syntax crib gaps** in probes | ~46 (19) | 1-5 each, ~90 | `Succ n` not `n + 1` (SW-6595, SW-7304); match arms under `:=` need deeper indent (SW-7129, SW-7342); `import Std (Fail)`, `(byDecision)`, `(auto)`, `(Text)` (SW-7132, SW-6971, SW-7342); keywords `opaque`, `with`, `cases`, `byFacts` (SW-7308, SW-7316) |
| 11 | **Scripted edits against the Edit rule** | 77 (23) | ~60 for the 12 that failed | failures: "a perl -0pi edit landed at the top of module.rs" (SW-5653); "sed-edited 90 snapshots wrongly" (SW-7088); half-applied scripts (SW-5454, SW-5894, SW-5770). Scope questions: line-addressed `sed` (SW-5605), sweeps (SW-6959), renames (SW-1892), `docs/` (SW-6970), scratch probes (SW-7030) |
| 12 | **Brief against standing rules**: move the ticket or not, where a note goes, may a paper lane probe, the wrong model in the trailer | ~28 (4) | 1-2 each, ~45 | "lane rules say move the ticket, my briefs say don't touch tickets.json; both followed the brief but asked which wins" (SW-5279, SW-6545); also SW-5687, SW-5883, SW-6710, SW-7327 |
| 13 | **zsh and GNU tools** beyond the `sed` line | ~33 (6) | 1-2 each, ~45 | `echo ==` (16 entries, e.g. SW-5404, SW-7266); `$M:crates` read as a modifier (SW-5476, SW-6823, SW-6843); a glob matching nothing (SW-5612); GNU `cp`, `stat`, `tail` (SW-5417, SW-6380, SW-7298) |
| 14 | **`tools/fmt`**: its namespaces aren't one per file (16); the GLOSSARY line-number hook (7) | ~22 (3) | 1-11 each, ~45 | "`lint Fmt.Rules` is E-NAMESPACE-UNKNOWN and `Fmt.Blank` silently found 0 fixes (10 min)" (SW-6542); "check Fmt.Rules fails" (SW-7340, SW-7334); "running one tools/fmt test took 3 min to find" (SW-6692) |
| 15 | **Findings filed without a repro file** | ~14 (7) | 5-25 each, ~120 | "25 min guessing" (SW-7091); "real SW-6788 repro found only by grepping transcripts (15 min)" (SW-6794); SW-6915, SW-6910 |

Checked against the files for this review:

- `tools/fmt/src` has four main namespaces, shared across files:
  `Fmt.Tests` (16 files), `Syntax` (12), `Fmt` (9), `Fmt.Later` (5).
- `rg` finds 111 distinct `STITCHWORT_*` names in `crates/`.
  `docs/testing.md` names about 15.
- `STITCHWORT_RETRY_METRICS` is only in `docs/workflow.md`.
  `STITCHWORT_BORROW_DUMP` is in no doc.
- `task load:wait` (Taskfile.yml line 1582) prints nothing until it ends,
  and exits 1 at its cap.
- `task worktree:new` still leaves the release build to the lane (W2 of
  the last review was not taken up).
- The lane agent definitions still say "`board edit --body-file` replaces
  the whole body", though `board note` exists. They say `nice -n 15` where
  `CLAUDE.md` says `nice -n 19`. They have no "the brief wins" line and no
  "stop only your own jobs" line (W6 of the last review).
- The Edit-rule conflict is real. This lane's harness prompt says, under
  bypass permissions mode, that small file changes "with sed, heredocs, or
  short scripts" are fine; its brief said none of them.

## 2. Instruction changes (Matt approves)

**I1. Say what the Edit rule covers** (`CLAUDE.md`, "Lane agents", the
`sed`/zsh bullet). Replace "and use the Edit tool for source edits, not
scripts (a script's anchor can match twice or nothing; D3740)" with:

> Files git tracks or that you will commit (source, tests, snapshots, docs,
> your own review or note): change them with the Edit and Write tools only,
> not `sed -i`, `perl -pi`, a Python or heredoc script, or `>`/`>>` (a
> script's anchor matches twice or nothing, silently: 12 lanes in December).
> For one change at many sites use Edit's `replace_all`; for a rename across
> files, a script is allowed if it checks each file's match count and you
> read `git diff --stat` afterwards. Scratch files (probes, generators,
> logs) may be written any way; quote a heredoc's delimiter (`<<'EOF'`).
> This holds whatever the harness's general guidance says about shell edits.

- The decision for Matt is whether counted scripts are allowed for sweeps
  (SW-6959 and SW-1892 asked). I'd allow them. The alternative, strict and
  enforced by a hook, costs lanes a 90-site rename by hand.
- Either way the rule should say it outranks the harness note.
- Briefs then drop their own "no heredocs" line, which currently reads as
  covering scratch probes (SW-7030, SW-7307, SW-7342).

**I2. The background call, literally** (the three `.claude/agents/*-lane.md`
files, the "Anything that may take over two minutes" bullet). Replace
"Never `&` inside a call" with:

> The call is the Bash tool with `run_in_background: true` and the plain
> command, for example `nice -n 19 nix develop -c task build >
> $S/build-1.log 2>&1; echo DONE >> $S/build-1.log` (with `$S` written out
> in full: variables don't survive between calls). No `&`, `&!`, `nohup` or
> `( … ) &` anywhere in it: the notice then fires for the launcher at once
> and the job is orphaned. Two jobs at once are two such calls. Use a new
> log name for every run (an old log's `DONE` ends the wait at once), and
> never pipe a build or test through `| tail` or `| head`. To sample a
> running command, use `task profile:check` (T3), not a hand-made `&`.

About 45 min a week.

**I3. Fix the misleading std line** (the same three files, "Where things
are"). Replace "a std file is `check --std --std-dir crates/elab/src/std
FILE`" with:

> a std file is named relative to the std folder, never by repo path:
> `./target/release/stitchwort check --std --std-dir crates/elab/src/std
> Nat/Arith.sw` (add `--warnings` to see warnings; `lint --std` and `test
> --std` take the same form); a loose probe file is plain `check FILE.sw`

The theme has nearly stopped (one entry since 15 Dec), so this is cheap
insurance. T8 removes the trap itself.

**I4. The brief wins; `board note`; own jobs** (the same three files).

- Add: "Where your brief differs from these standing lines or from
  `dev/briefs/*.md` (the board, where a note goes, whether you may run
  probes), the brief wins."
- Replace the `board edit --body-file` sentence with "append notes with
  `./board/board note N TEXT`, run from your worktree".
- Add the last review's W6: "stop only jobs you started, by PID or
  TaskStop; never `pkill`, `killall` or `pgrep -f`". Since then SW-5549
  killed Overmind's rolling build and SW-1936 used `pkill -f`.
- Make `nice -n 15` agree with `CLAUDE.md`'s `nice -n 19`.

**I5. Who waits for load** (`docs/workflow.md`, "Lane count and load", last
paragraph; a process rule, so Matt's).

- Today the orchestrator holds new lanes above load 15, and each lane then
  waits again before its first build. The second wait is the costly one,
  and three lanes on 19 Dec were stopped by the cap anyway.
- Proposed text: "The orchestrator's hold is the gate. A lane builds at
  once at `nice -n 19` with 4 jobs, and uses `task load:wait -- 8` only
  before a timing it will report."
- If Matt prefers to keep the lane-side wait, T7 makes it bearable.

About 50 min a week.

**I6. zsh words** (`CLAUDE.md`, the same bullet, after "an unquoted
`$files` is one word"). Add:

> a word starting with `=` is expanded (`echo ==` fails: quote it),
> `$v:path` applies a modifier (write `${v}:path`), and a glob that matches
> nothing is an error; `cp`, `stat`, `tail` and `xargs` are GNU too
> (`/bin/cp -c` clones)

**I7. What counts as "failing before"** (`CLAUDE.md`, the "Every bug fix
carries a test" bullet). Add:

> Show it failing by running the new test or its repro against the base
> commit's binary (`task build:base`, T5), not with `git stash`, a
> temporary guard or a revert. "Not reproduced on the base" is a result:
> report it and stop.

SW-6516 and SW-7038 asked; SW-7107 and SW-7095 added guards and rebuilt.

## 3. Brief rules (additions to `docs/workflow.md`, "Brief-writing rules")

**B1. A skeleton with fields that can't be silently left out.** Every
build-lane brief starts with these lines, each filled or marked "none":

```
Worktree:   <path>            Scratch: <path> (created)
Base:       <hash> (git merge-base with main); "before" = task build:base
Clock:      started HH:MM, report at HH:MM, stop at HH:MM
Repro:      <file in dev/repros or pasted>, replayed on the base at HH:MM: <output line>
            | none: your first step is to make one; "not reproduced" is a result
Unverified: <each relayed claim or suspected cause, with who said it>
Tests:      <full filter>: N tests, S seconds (from task test:count)
Board:      move to review | don't touch
Differs from standing rules: <what, or nothing>
```

- It turns rules 2, 4, 5, 9 and 11 into fields.
- "Unverified" answers the commonest complaint of 15-19 Dec: SW-7289,
  SW-7338, SW-7340, SW-7129, SW-7284, SW-7028 and SW-7038 each lost 3 to
  25 min to a relayed claim stated as fact.
- If half of theme 1 goes, about 120 min a week: the largest item here.

**B2. A finding ticket carries its file.** A ticket filed from a lane
report names a repro at `dev/repros/SW-N-*.sw` or a path under
`docs/reviews/`; the lane's report gives it. The agent definitions' "findings
worth filing as tickets" gains "each with the failing file, committed under
`dev/repros/`". About 30 min a week.

**B3. Main's release binary is never a baseline.** It is rebuilt by
verifiers and by `test:example`. A brief may point at it for a quick look
at unchanged behaviour while the lane's own build runs (lanes valued that:
SW-6861, SW-6957), but never for a measured "before" or as failing-first
evidence.

**B4. Standard line for `tools/fmt` lanes** (in "Writing a brief"):

> **Touches `tools/fmt`:** its namespaces are `Syntax`, `Fmt`, `Fmt.Later`
> and `Fmt.Tests`, each over many files, so `cd tools/fmt && stitchwort
> check Fmt` (there is no `Fmt.Rules`); one test is `stitchwort test
> Fmt.Tests --only 'NAME'`; `lint` takes the file path there; a check after
> a compiler change is about 30 min cold, so background it; `GLOSSARY.md`
> pins `Meaning.sw` line numbers (`tools/fmt/dev/check-glossary.sh`, run by
> the pre-commit hook); `dev/fmt-twin --sw` needs an absolute path.

The same lines go at the top of `tools/fmt/NOTES.md`.

## 4. Tooling and docs tickets (the orchestrator can file), by time saved

| # | Ticket | What | Model, est. | Saves (est.) |
|---|---|---|---|---|
| T1 | `task test:count -- -E '…'` and `task test:example NAME=… DRY=1` | Print how many tests a filter matches, which binaries would build, and each test's last time from `target/test-inventory.json`, building nothing; for examples, the matched file names; exit 1 on zero matches. The orchestrator runs it on every filter in a brief (B1). | Sonnet, 30 min | ~60 min/week |
| T2 | An index of debug switches, kept honest by a test | One table in `docs/testing.md`, "Debugging environment variables": name, what it prints, value form, stream; one row per `STITCHWORT_*` read in `crates/` (111 today). A test in the style of `codes::every_code_is_listed` fails when one is missing. `stitchwort dev env` prints the table. The lane agent definitions gain "before an `eprintln!` and a rebuild, look in that table". | Sonnet, 45 min | ~50 min/week |
| T3 | `task profile:check -- [--seconds N] COMMAND…` and `task profile:tree -- REPORT [--under FRAME] [--depth N]` | Start the command, attach `sample` from its start (`-wait`), write the report to scratch through `c++filt -n`, pick the busiest thread, then print `perf:sample-top`'s table and an inclusive-time tree that survives truncated deep stacks. Collect the scratch scripts four lanes wrote on 16-19 Dec (SW-7300's `prof.py`, SW-2021's `callers.awk`) into `dev/`. SW-7114 delivered only the summary half. | Sonnet, 45 min | ~60 min/week while speed work runs |
| T5 | `task build:base -- [COMMIT]`, and a commit in `--version` | Build `git merge-base HEAD main` (or COMMIT) into `<scratch>/base-<hash>/` with the kache config, following the recipe already in `docs/testing.md` ("A 'before' binary without git stash"); print the binary's path. `stitchwort --version` prints the commit it was built from (it prints `stitchwort 0.1.0` today), so anyone can tell which commit a binary is. | Sonnet, 40 min | ~50 min/week |
| T4 | `docs/testing.md` front page | Replace "Running tests in a lane" (11 bullets of 300-2,000 characters) with a table: "to do X, run Y, details in section Z", one line each under 120 characters, with the long text moved under headings. Wrap `docs/testing.md` and the `docs/syntax.md` crib at 100 columns so grep shows a line, not a page. | DeepSeek, 30 min | makes T2 and the existing notes findable |
| T6 | `task worktree:new` builds | After the cache clones, build the release CLI (30 s to 6 min through kache) before the brief is sent, and print the time taken. Separately, find out why `task test:one` recompiles the workspace after `task build` (lanes report 3-6 min "for a second profile"; `task test:features` exists to prevent exactly that). | Sonnet, 30 min | ~30 min/week |
| T7 | `task load:wait` reports | Print "waiting, 5-min load N" at each check; at the cap exit 0 with "still N: carry on at nice 19"; default cap 300. Needed only if I5 keeps the lane-side wait. | DeepSeek, 10 min | ~20 min/week |
| T8 | `--std` accepts a path | `check`, `lint`, `test` and `audit --std` accept a path that exists on disk under the std folder (absolute or repo-relative) as well as the std-relative name. | Sonnet, 30 min | ~25 min/week |
| T9 | Crib additions (`docs/syntax.md`, each line checked) | `Succ n` patterns; match-arm indentation under `:=` and at a block's end; imports for `Fail`, `byDecision`, `auto`, `Text`, `List`, `Function`; reserved words lanes tripped on (`opaque`, `with`, `cases`, `byFacts`, `test`, namespace `Main`); `-- expect-error: CODE` on line 1 of a reject example; `stitchwort.yaml` takes `sources:` and refuses `name:`; keep a probe function out of line (recursive) so the optimiser doesn't inline it. | Sonnet, 25 min | ~25 min/week |
| T10 | `task guide:one CHAPTER=…` | Check or re-record one guide chapter's quotes; the whole test takes 113-218 s (15 entries, mostly 1-14 Dec). | Sonnet, 30 min | ~10 min/week |
| T11 | Check the lane clock | Three lanes on 18-19 Dec said `date` moved implausibly slowly (SW-7266, SW-7258, SW-7265; SW-5961 said the same earlier in the month), and this lane's `date` showed about five minutes for the whole review, which makes the 1.5× stop rule unreliable. Compare `date` in a subagent with the main session's over ten minutes. | orchestrator, 5 min | unknown |

A hook is an option for I1 and I2: a PreToolUse check in
`.claude/settings.json` that refuses a Bash command containing ` &` at a
command's end, or `sed -i`/`perl -pi` on a tracked path. SW-7036 asked for
one. It is harness configuration, so Matt's, and I'd try the clearer
wording first.

## 5. Already fixed or fading (don't re-propose)

- **Foreground cap** (47 entries, 4 since 15 Dec): the agent definitions
  and rule 14 say 110 s since 2 Dec.
- **Scratch folder missing, logs in the main checkout** (30 entries, 1
  since 15 Dec): briefs create the folder since SW-6686.
- **Bare test names building everything**: `task test:one` refuses a filter
  without `package(...)` (SW-6993). What is left is filters that are wrong
  (T1).
- **`load:wait` exists** (SW-7034), **`board note` exists**, **`snap:hashes
  NAME=` takes example names and says so**, **`test:example UPDATE=1`**
  (SW-6665), **the pre-commit hook and core std files** (SW-6009), **a
  runnable `main` in the crib** (SW-7076), **the "before" recipe as text**
  (SW-7092), **native measuring** (SW-7269, SW-7292), **`perf:sample-top`**
  (SW-7114).
- **From the last review:** W1, W4, W5, W7c and W8 were adopted. W2 is T6
  here, and W6 is in I4.

## Not covered

- 26-28 Nov and most of 29-30 Nov in `2026-11.md` (about 185 rows).
- Friction with the language, tactics or std.
- Whether each "undocumented" note was already in the docs on the day the
  lane wrote it: I checked four with `git log -S` (the three in the
  summary, and "`--timings` prints to stderr", added 16 Dec).
- No proposal was tried. The task names are suggestions, and nothing was
  built or run beyond reading `Taskfile.yml`.
