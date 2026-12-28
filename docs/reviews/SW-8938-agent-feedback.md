# What cost the lanes time in December 2026 (SW-8938)

Every lane ends its report with "Working friction", collected in
[2026-12.md](../agent-feedback/2026-12.md). This is a reading of the whole
file as it stood on the morning of 28 December (1,427 entries). The first 785
entries, to 19 December, were already reviewed in
[SW-7347](SW-7347-agent-feedback-review.md), and most of the tools it asked
for exist. So the counts below are for the 639 entries since then, 19
(evening) to 28 December, and SW-7347's figures stand beside them.

**In short.** Lanes lose far more time waiting for compiler builds than to
everything else together: at least 50 hours in nine days. No other cause
comes to more than 7 hours. The first three proposals are about that, and the
rest are small beside them.

How the numbers were made:

- **Minutes** are those that the entries state, added up by hand. They are
  the lanes' own estimates. Where an entry gives a range I took the middle,
  and for "most of 49 minutes" a cautious part.
- Most entries state no minutes, so every total is a lower limit.
- One entry is one line of the log, often for several tickets of one lane.
- A minute of waiting costs a lane's clock but few tokens, and some lanes
  worked on something else meanwhile. A minute lost to a wrong brief costs
  both.

## 1. The causes

"Before" is SW-7347's estimate for 1 to 19 December, where it had the same
theme. It multiplied entries by a typical cost, so it is not comparable to
the minute.

| Cause | Entries with minutes (all that mention it) | Minutes stated | Before | First and last | Examples |
|---|---|---|---|---|---|
| **Waiting for builds**: the queue for a build slot, the load limit, and the builds themselves | 126 (about 180) | **2,990** | about 240 | 1 to 28 Dec | 70 of 97 min queueing (SW-7784); 35 of 103 min over five builds (SW-8809); 25 min that a folder handed over built would have saved (SW-8867) |
| **Checking the library again**: each new folder, new compiler or library edit starts from an empty cache | 58 (about 65) | **417** | not counted apart | 1 to 28 Dec | 20 min in ten rounds (SW-8563); 12 min in all, 2 to 2.5 for each edit (SW-8783); a check stopped by a time limit keeps nothing, three lost (SW-8379) |
| **A brief or ticket that was wrong**: a guessed cause given as fact, something that doesn't exist, no program that shows the fault | 32 (about 85) | **316** | about 650 | 1 to 28 Dec | the thing to be replaced was already fast (SW-7637, 25 min); two programs named that don't show the fault (SW-8800, 10 min); "a ticket's cause was wrong" (SW-8829, 10 min) |
| **Not knowing the state of the base**: a compiler older than its library, a baseline that isn't one, failures and hash snapshots already stale before the lane began | 44 (about 80) | **316** | about 200 | 1 to 28 Dec | half an hour over two sessions on a mismatch taken for bad memory (SW-8372, SW-8363); known failure missing from the brief (SW-8710, 10 min); eight stale snapshots recorded and put back (SW-8745, 8 min) |
| **Lanes that stalled, or a Mac that slept** | 6 (about 14) | 248 | not counted | 22 to 26 Dec | 90 min unnoticed (SW-7484); the Mac asleep for 24 min (SW-8423) |
| **Builds made only to print something** | 15 (about 50) | **203** | about 300 | 1 to 28 Dec | a dozen probes of 5 min (SW-8551); four builds to find where goals are looked at (SW-8762); three to learn why a note was missing (SW-8749) |
| **A test filter that picked the wrong tests**, or far too many | 21 (about 26) | 150 | about 260 | 1 to 28 Dec | 20 min of tests that load the library from source (SW-8868); four server tests of over 200 s each (SW-8916, 12 min) |
| **Probes that were gone** | 9 (about 20) | 62 | about 120 | 12 to 28 Dec | rebuilt from a report (SW-7439, 10 min); a generator written again (SW-8899, 10 min); many old tickets name deleted folders (SW-8931, 10 min) |
| **Sources changed during a build**, or their times touched | 8 | 58 | - | 1 to 28 Dec | `git reset` cost a 9 min rebuild of the same code (SW-8884); an edit while tests compiled (SW-7883, 8 min) |
| **Time limits**: the two-minute limit on commands, a limit that counted the queue, one hanging example | 10 (about 40) | 57 | faded | 1 to 27 Dec | a limit on a queued clippy (SW-7915, 9 min); one example ran 600 s unnamed (SW-8550, 15 min) |
| **Names in the library**: a loose file can't declare in `Std`, a name was taken | 5 (about 10) | 29 | - | 5 to 28 Dec | probes renamed by script (SW-8162, 8 min); a taken name (SW-8745, 5 min) |
| **One commit for each ticket** where tickets share a file | 5 (about 10) | 17 | - | 13 to 27 Dec | four tickets in one file (SW-8130, 5 min) |
| **The commit hook** | 7 (about 29) | 14 | - | 1 to 28 Dec | sets unsaved edits aside while other runs read them (SW-8559); its 90 s run out on library files (SW-8387) |
| **Documents too long**: the common brief, the proving guide, lines of thousands of characters | about 20 | hardly any stated | - | 2 to 28 Dec | the guide takes five reads (SW-8162); the common brief "several minutes to read" (SW-8553); `docs/syntax.md` lines that conflict at every merge (SW-8258) |
| **Rules that disagree** | about 15 | about 15 | about 45 | 2 to 28 Dec | two limits on load (SW-7692, 15 min); who moves the ticket (SW-7734) |

Two things about the largest cause.

- **It has already come down.** In twelve lanes of the night of 23 December
  that state both figures, the middle lane spent 47% of its time waiting
  (SW-7607 to SW-7900). In fifteen lanes of 27 December it was 31% (SW-8717
  to SW-8888). In between came first come first served, one command for all
  the builds, `BUILT=1`, and less load.
- **Lanes that need no build are fast.** Six entries say that they needed no
  build or didn't queue, and took 13 to 20 minutes against estimates of 35 to
  90 (SW-8608, SW-8628, SW-8657, SW-8421, SW-8844, SW-8859).

## 2. Already mended, so not proposed again

- `--std` takes a repo path (SW-7358). The crib in `docs/syntax.md` has the
  commonest gaps (SW-7359).
- `task test:count`, `build:base`, `worktree:new` with a build,
  `profile:check`, the table of `STITCHWORT_` variables and `stitchwort dev
  env`, `guide:one`, `guide:refill`: all from SW-7347's list.
- `task steps:compare`, `wrong-arms`, `examples:alone`, `task cap`,
  `dev/with-postgres`, `test:hashes BASE=` and `test:warm`, and the list of
  tests over a minute in `docs/testing.md`.
- Slow starts of `nix develop` (4 to 12 min with a dozen lanes): a saved
  shell. The Mac sleeping: the orchestrator runs `caffeinate`. Stalled
  lanes: the last one in the log is from 23 December.
- The rules on `&`, reused log names, copying a compiler before its build has
  ended, and stopping other lanes' jobs are in the common brief. They are
  still broken now and then, but cost little.

From SW-7347, these did **not** land: its texts for `CLAUDE.md` and the lane
agents' files (what the Edit rule covers, "the brief wins", the zsh words),
its form for briefs, the short front page for `docs/testing.md` (SW-7362,
backlog) and the check of the lanes' clock (SW-7361, backlog). I couldn't
tell from the repo whether Matt answered D4131 to D4133.

## 3. Proposals, the largest saving first

"Measured" means from the log's own figures. All savings are estimates.

### P1. One command for a lane's last build and checks (orchestrator)

**Problem.** A lane runs clippy, then builds the compiler, then each test
binary, then the hashes. Each command joins the queue again, 5 to 18 minutes
a time. The common brief asks for one build command, but the rest still
queues.

**Change.** `task lane:check -- TESTS` takes one place in the queue and does
everything in it, stopping at the first failure:

1. `cargo check --tests` and clippy for the crates that the branch changes;
2. the compiler, its runtime library, and every test binary that the named
   tests need, in one build;
3. copies the compiler to the lane's scratch folder under its commit's name,
   only if the build succeeded;
4. the source scans, the recursion guard and `codes::every_code_is_listed`,
   then the named tests;
5. `task test:hashes` for the named examples.

It refuses to start if a tracked file has uncommitted changes, and says so if
one changes while it runs. It prints one line for each step, with its time.

**Saves.** One lane made such a script by hand, and every check ran in about
15 minutes in one place in the queue (SW-7759, measured), after rounds that
had cost it 75 of 128. If a third of the waiting goes, about 100 minutes a
day over all lanes. It would also end most of "sources changed during a
build" and of old compilers copied by mistake.

### P2. Hand a lane a folder that is ready, with its state written down (orchestrator)

**Problem.** `task worktree:new` builds the compiler, but not the test
binaries, and the library cache of a scratch folder is empty. Many lanes
now get a used folder instead, which skips even that: its compiler is often
older than its library (SW-8234, SW-8235, SW-8367, SW-8693, SW-8818,
SW-8871). What fails or is stale on the base is kept by hand in the common
brief, and has been out of date three times (SW-8535, SW-8710, SW-8874).

**Change.** `task lane:ready -- SW-N [BRANCH] [CRATES]`, run before the brief
is sent, for a new folder or a used one:

1. puts the folder on its branch;
2. builds the compiler, and the test binaries of the crates named;
3. makes the lane's scratch folder and fills a library cache in it with one
   small check;
4. writes `STATE.md` in the scratch folder: the base commit; the compiler and
   the library that belong together; the baseline compiler; the tests known
   to fail; the snapshots not yet recorded.

The last two come from a file that the batch's check writes when it ends, not
from memory. The brief then says only "read STATE.md".

**Saves.** 25 minutes for one lane (SW-8867, the lane's estimate). Most of
the 316 minutes under "not knowing the state of the base", about 25 a day,
and part of the waiting: the build happens before the lane starts.

### P3. Let the queue decide how many lanes may build (Matt)

**Problem.** `CLAUDE.md` allows three build lanes and holds new ones above a
load of 15. In practice the queue has four slots and starts builds up to a
load of 20, or 30 at night, and on the night of 23 December a dozen lanes ran
at loads of 100 and more. Each lane then took two or three times as long, and
their estimates were wrong.

**Change.** Replace the sentence in `CLAUDE.md`, "Test budget", that begins
"and at most three build lanes run at once", with:

> and a new lane that changes Rust starts only while no build has waited
> longer than five minutes for a slot. Otherwise the next lane is one that
> needs no build (library laws, guide chapters, trials, papers), with a ready
> compiler.

The queue script would have to print its longest wait (`task load` is the
place).

**Saves.** Not hours of machine time: the same builds are done. It makes each
lane finish sooner, and gives the free places to the lanes that finish in 13
to 20 minutes. I can't put a number on it.

### P4. One library cache for all folders (orchestrator)

**Problem.** `check`, `doc`, `hash`, `test` and `lint` keep the checked
library in `.stitchwort` in the folder where they run. A new folder or a new
compiler starts from nothing: 1 to 4 minutes, longer under load, and a run
that is stopped is lost. New users of the language meet the same wait.

**Change.** Take SW-8249 from the backlog to next. The commands read and
write the library's entries in the user's shared cache, which the editor
already uses for files outside a project
(`$XDG_CACHE_HOME/stitchwort/lone`), and keep only the project's own entries
in the folder. Three conditions from the log:

- entries of several compilers and several copies of the library stay side by
  side (today two library folders sharing one cache push each other's entries
  out, SW-8645);
- each finished file is kept when a run is stopped;
- after ten seconds the command says how far it is.

**Saves.** 417 minutes were stated in nine days, about 45 a day. Perhaps half
goes. The rest is checking what an edit really changed, and tests that read
the library from source on purpose.

### P5. A brief says what was run and what was guessed (orchestrator)

**Problem.** The rules for briefs in `docs/workflow.md` (D3740) already
forbid nearly every case in the log. They are 17 points of advice, and a
hurried brief leaves them out without anybody seeing it.

**Change.** Every brief that builds something begins with these lines, and
none may be missing:

```
Ticket:    SW-N          Folder, branch:           Scratch:
Shows it:  <file and command>, run on <commit>: <the line it printed>
           | nobody has run one: making it is your first step, and
             "it doesn't happen" is a result
Guessed:   <each cause or claim that nobody checked, and whose it is>
Exists:    every path, test and example named here was looked up at <commit>
Decided:   <what was searched for in docs/proposals, and what was found>
Beside you: <lanes changing the same code, or "none">
```

The same first line goes on a ticket filed from a lane's finding: the program
as text, the command and the output.

**Saves.** Half of the 316 minutes stated, about 20 a day, and here the
tokens are saved too. Two of these lanes built something that turned out
not to be wanted (SW-7637, SW-7733), which the minutes don't show.

### P6. Switches for the questions that lanes keep building for (orchestrator)

**Problem.** A lane that wants to know why a message is missing adds a print,
and waits for a build of 3 to 8 minutes, often several times.

**Change.** One ticket for four switches, each asked for in the log:

- where a message or note is made, and why one was left out (SW-8423,
  SW-8749, SW-7768; SW-8857 in the backlog is one case);
- when a retry replaces an error, both errors and the steps that each try
  took (SW-8600, SW-8740);
- which failure a `cases` hands to the one around it (SW-8906);
- the steps of each comparison, for one named theorem (SW-8551).

And one line for the common brief: "A build that only adds a print: first
look at `stitchwort dev env`, and at `lldb -b` with a breakpoint on the ready
compiler (docs/testing.md, 'Finding where a message is built')."

**Saves.** Half of the 203 minutes stated, about 10 a day.

### P7. A test run says what it will cost before it starts (orchestrator)

**Problem.** A filter such as `/cases/` or `a_search_` also picks tests that
take minutes. `task test:count` would show it, but one has to think of it.

**Change.** `task test:one` and `task test:ready` print the number of tests
picked and their last known times. They refuse a run whose known times come
to more than two minutes, naming the slowest five, unless `SLOW=1` is given.
A filter that picks nothing fails in both.

**Saves.** Most of the 150 minutes stated, about 15 a day.

### P8. A short core for the proving guide (the split: orchestrator; the line in `CLAUDE.md`: Matt)

**Problem.** `docs/proving-guide.md` is 130 KB, about 33,000 tokens
(estimated at four characters each). `CLAUDE.md` tells every proof lane to
read it first. It takes five reads, and a sixth of it is a list of error
codes that one only needs when the error appears. The common brief, which is
what lanes now follow, doesn't mention the guide at all.

**Change.** The page becomes a core of about 15 KB, and the rest moves to
pages beside it, unchanged. The core holds:

- the six rules, without their history;
- a dozen one-line rules for statements;
- the order of work: state it with `?`, look for a counterexample, search for
  a lemma, then the tools from the smallest up;
- the table "goal: tool", as it is now;
- the search commands;
- one line for each error code, with a link;
- what the report says;
- the table below.

| Lane | Reads besides the core (size today) |
|---|---|
| Library | Writing statements (10 KB); Checking, auditing and testing a std lemma (2 KB); Keeping proofs cheap to check (4 KB) |
| AoC day | Writing statements (10 KB); Workflow in full (11 KB); induction along a function (4 KB); Cost bounds through a `{Fail}` computation (5 KB) |
| Formatter | `byWalking`, `match reify` and decision records, from Tools (7 KB); One proof for several cases (3 KB); Keeping proofs cheap to check (4 KB) |
| Services and databases | Proving two effectful computations equal (5 KB); `match reify` (2 KB); [laws-across-abilities.md](../proposals/laws-across-abilities.md) |
| Any, when it happens | Common errors, by code (20 KB); Performance pitfalls (5 KB); Behaviours lanes rediscover (11 KB) |

The library page should also gain what library lanes learnt this month: a new
file needs no registration; a loose file can't declare names in `Std`; doc
examples in one file share a namespace; editing the definition behind a
native switches it off, so run `pinned_hashes::`; a definition proved equal
can still cost more steps, so try the newest trials' projects. And one
correction: the guide says that a library `test` has to be copied to a loose
file to run, but `stitchwort test --std` runs it.

In `CLAUDE.md`, "Lane agents", "Proof lanes read docs/proving-guide.md first"
becomes: "Proof lanes read the core of docs/proving-guide.md first, and the
sections that its table names for their kind of work."

**Saves.** About 20,000 to 25,000 tokens and a few minutes for each proof
lane (estimated).

### P9. Keep the probes when the scratch folder goes (orchestrator)

**Problem.** Tickets name probe files in scratch folders. The folder is
deleted when the lane is merged, and weeks later the next lane writes them
again. SW-7347 asked for them to be committed, and 52 folders in
`docs/reviews` now hold probes, but nothing checks.

**Change.** Two steps that don't depend on memory:

- a task for closing a lane, used in place of `rm` on its scratch folder. It
  lists every `.sw` file and script there that the lane's report, its commits
  or a ticket names. It copies them to `docs/reviews/SW-N-probes/` (`.sw` as
  `.sw.txt`) before it deletes anything;
- `board add` and `board note` warn when the text names a path under a
  scratch folder.

Generators and comparison scripts that a second lane asks for go to `dev/`,
as `wrong-arms` and `steps-compare` did.

**Saves.** 62 minutes were stated in nine days, and about 120 estimated in
the weeks before, so 7 to 10 a day. More for the old tickets that can't be
tried at all.

### P10. The lanes' rules in one place, in the repo (moving them: orchestrator; `CLAUDE.md` and the agents' files: Matt)

**Problem.** The rules that lanes really follow are in `common-brief.md`, in
the scratchpad of one session. So are the saved shell (`dev.sh`), the build
queue (`shim/cargo`) and the older memory cap (`capped.py`). A restart or a
clean-up can remove them; no other session or machine has them, and no commit
shows how they changed. Overmind keeps a second copy of the rules. The brief
also grows at its end: it names batch 97's compiler as the newest near the
top and batch 98's near the bottom.

**Change.**

1. Move the brief to `dev/briefs/lane.md`, and the shell and the queue to
   `dev/`. Use the repo's `task cap` in place of `capped.py`. What changes
   daily ("Known now", ready compilers, failures) goes to P2's `STATE.md`.
2. Cut the agents' files (`.claude/agents/*-lane.md`) to: who you are, read
   `CLAUDE.md`'s "Lane agents" and `dev/briefs/lane.md`, your own trailer,
   and the "Working friction" paragraph.
3. Add to `CLAUDE.md`, "Lane agents": "Where these rules differ,
   `dev/briefs/lane.md` wins over this file and the agent's file, and your
   own brief wins over all of them. Scope, trust and what Matt has decided
   are never changed by a brief."

**Saves.** Few minutes of the log, perhaps 5 a day. The reason to do it is
the risk of losing the scripts, and the list in the next section.

## 4. Instructions that differ from place to place

| Subject | Where, and what each says | Suggested |
|---|---|---|
| Moving the ticket | `CLAUDE.md`, `docs/workflow.md` ("Agents move their own tickets") and the agents' files: the lane does. Common brief, `dev/briefs/design.md`, `review.md`: never touch the board | The orchestrator does |
| Load limit | `CLAUDE.md` and `docs/workflow.md`: 15. Queue script: 20, and 30 from 22:00 to 07:00. Common brief: 20 | The queue's figure, once (P3) |
| How many build | `CLAUDE.md`: three lanes. Queue script: four builds, or two while a batch is checked | P3 |
| Priority | Agents' files: `nice -n 15`. `CLAUDE.md`, `docs/testing.md`, common brief: 19. `Taskfile.yml`: both | 19 |
| Shell | `CLAUDE.md`, "Always": `nix develop -c`. Common brief: not that, but `dev.sh` | `dev.sh`, once it is in the repo |
| Soundness examples | `docs/workflow.md`: a lane that touches the kernel or kernel terms runs the whole set. Common brief: a lane doesn't, the orchestrator does on the final commit | Settle it: this one guards against accepting false proofs |
| Prelude hash snapshot | `docs/workflow.md`: commit it with a library change. Common brief: don't run it, it is stale on a branch until its batch records it | Common brief |
| Running tests | `docs/workflow.md`, rule 13: `task test:one`, not raw `cargo nextest`. Common brief: one raw `cargo nextest run -p … --no-run`, then the built tests | P1 replaces both |
| Waiting for a job | Agents' files: a notice arrives after your next tool call. Common brief: nothing wakes you, poll the log | Common brief |
| Stopping a job | `docs/workflow.md`: `dev/stop-mine`. Common brief: by PID, after `lsof` shows its folder | `dev/stop-mine`, named in the brief |
| Memory cap | `docs/testing.md`: `task cap`. Common brief: `capped-ns.sh` and `capped.py` in the scratchpad | `task cap` |
| Co-author line | Agents' files: each its own model, and Sonnet 5.5. Common brief: Opus 5.6 for everybody | "Your own", with the versions corrected |
| AoC sources | `CLAUDE.md`: a lane may check the day it edits. Common brief: never edit `aoc/`, though a lane's own brief once asked for it (SW-8852) | Say "unless your brief names a day" |
| Programs in a paper lane | `design.md` and `review.md`: run nothing. Briefs often allow probes with a ready compiler | Allow probes with a ready compiler, one at a time |
| Changing files by script | `CLAUDE.md`: the Edit tool only. The harness tells lanes that short scripts are fine | SW-7347's text (I1), if Matt agrees |
| Library tests | `docs/proving-guide.md`: copy the test to a loose file. `docs/testing.md` and the agents' files: `test --std` | `test --std` |
| Python | Common brief: `python3` isn't on the path, and, further down, `python3 -I S/capped.py` | Goes with `task cap` |

## 5. What this doesn't show

- The minutes are the lanes' words. Nothing was timed for this review, and no
  command or proposal was tried. How often an entry mentions a cause was
  counted by searching for words, so those counts are rough.
- Waiting and building can't be told apart in most entries, so the first row
  holds both.
- The lanes' clock may be wrong. SW-7361 is still open, and `date` moved by
  two minutes while I read this whole file. If the clock is slow, the stated
  minutes are too low, and the rule to stop at 1.5 times the estimate doesn't
  work. Comparing `date` in a lane and in the main session takes five minutes
  and should be done first.
- Friction with the language, tactics and the library was left out, as in the
  earlier reviews.
- Reviewed to here: SW-8162's entry of 28 December, the last in the file.
