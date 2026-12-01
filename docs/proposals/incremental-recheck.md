# Fast re-checks after an edit (SW-3114, SW-1382, SW-1404)

Design note, Opus paper lane, 1 Dec 2026. Nothing here is built. Matt
(1 Dec 2026): the playground should be "nippy for people landing on it".
The goal: after an edit, a re-check should cost about what the edit can
change, not the whole file or project.

Marks: **[measured, date]** a number from a lane's run (the source is
named); **[read]** from the code at `8afdf5480`; **[estimated]** my
reckoning. No build, test or benchmark was run for this note.

## 1. In short

**The problem.** In the editor and the playground, an edit to one AoC day
re-checks far more than the day:

- the session is a stack, and the day sits low in it, so every edit drops
  and replays the ~287 namespaces checked after it (§2.1);
- the navigation index is rebuilt over the whole project, twice per edit
  (§2.2);
- the edited namespace is re-elaborated whole, whatever part changed, and
  so are the library files it loaded (§2.3).

**The change.** Four steps, each useful alone:

1. **The focus on top**: keep the edited namespace and its dependants at
   the top of the session's stack, and slide the background check
   ("sweep") in under them. An edit then drops only that top (§3.1).
2. **Answers per step**: index only the namespaces just checked (§3.2).
3. **A library layer**: library files a namespace loads stay loaded across
   its re-checks (§3.3).
4. **Declaration-level re-checks**: within the edited namespace,
   re-elaborate only the changed declarations and those whose inputs
   changed. Replay the rest from memory, with the kernel checking them
   again (§3.4).

**What it should do** [estimated, from the §2 numbers]: on the 13 Nov
profile, a re-check after editing an opened AoC day took 5.1 s natively
and 27-36 s in the browser. Steps 1-2 make it the day's own namespaces:
about 0.3-0.5 s natively, a few seconds in the browser. Step 4 makes a
proof edit in a long proof namespace cost that proof plus a replay of the
rest (Day 2's proofs: about 0.95 s to an estimated 0.1-0.3 s).

## 2. Where the time goes today

### 2.1 The stack throws away what the edit can't affect

`LiveProject` checks one namespace per step and marks the session before
each (`crates/driver/src/live.rs:1144-1257`). On an edit, `plan_steps`
keeps the steps before the first changed one (`live.rs:1503-1510`) and
rewinds the rest (`rewind_to`, `live.rs:1653`). The session's journal is a
stack, so a rewind can't keep a later step while dropping an earlier one
(`crates/driver/src/rewind.rs:20-26`) [read].

Since SW-2915 (11 Nov, `ac2a4a743`) the plan checks the edited namespace
first, so its diagnostics come at once, and the *settled* steps (dropped
but not affected) after it (`live.rs:1602-1621`). So the edited namespace
is never on top: the next edit drops the settled steps again, and they
are replayed again. The module doc (`live.rs:5-13`) still describes the
order before SW-2915 ("those that neither changed nor use what did are
checked again first"): stale (finding F1, §6).

Measured on the whole AoC project through the LSP `Inline` server
(docs/reviews/SW-3071-profile.md, **[measured, 13 Nov]**, old):

| | Native | Browser |
|---|---|---|
| First check | 87-88 s | 112 s |
| Re-check after editing Year2025/Day02 | 5.1-5.2 s, 287 of 290 namespaces replayed | 27-36 s |

Of the native re-check: replaying definitions (`admit_trusted_def`) ~32%;
`LiveProject::answers` run twice ~21%; re-elaborating the 3 edited
namespaces ~12%; `library_unchanged` re-hashing library files per replayed
namespace ~6%.

The browser's extra ~22 s was not replay. In SW-3113's browser trace,
**[measured, 13 Nov]** (docs/reviews/SW-3113-browser-recheck.md), six
namespaces whose proofs overflowed the playground's 512 KiB stack budget
were never cached, so each edit elaborated them again (20 s of 27 s);
280 replays took 1.9 s and `answers` 2.1 s. Since then, `Exhausted`
(SW-4862, `live.rs:676-720`) leaves an overflowing namespace unchecked
until its text changes, which should remove most of that 20 s [read; not
re-measured]. Both profiles predate interface digests (SW-4707, 23 Nov),
the core from the cache (SW-4814, 25 Nov) and the sweep's 300 ms quiet
(SW-4928, 28 Nov; `crates/lsp/src/lib.rs:4518`). The playground sets no
`sweepQuietMs`, so its sweep starts at once [read]. All shares need
measuring again (§4, stage 0).

### 2.2 The navigation index is rebuilt for the whole project, twice

The checker publishes after the focus namespace and again when the plan
is done (`lsp/src/lib.rs:4605-4617`). Each `answers` builds
`index_data_of` (`live.rs:1292`, `crates/driver/src/nav.rs:431`) over
every program file the session holds. It is filtered by file, but
`navigation_index_for` (`crates/elab/src/nav.rs:936`) still walks the whole
navigation record. Each answer also covers every file of every step
(`live.rs:1267-1278`), on purpose: a later namespace can add to an earlier
one's answers, for example a use of a record's generated `ext` makes it a
symbol at its declaration (`live.rs:1255-1258`) [read]. ~21% natively,
2.1 s in the browser [measured, 13 Nov].

### 2.3 A namespace or a lone file is re-checked whole

Within a step, `check_project_namespace` elaborates the namespace whole
(`live.rs:1209`). A file on its own (`LiveFile`) rewinds to its base mark
and loads the whole file again (`live.rs:1868-1906`). The rewind also
drops every library file the check loaded on demand, so each edit replays
them from the library cache again (`rewind.rs:58-60`: "library files
loaded ... are forgotten") [read].

- SW-1382 **[measured, 5 Nov]**, old: a 226-line AoC day re-checks in
  1.46 s natively and 2.15 s in wasm as a file on its own. In the project
  it takes 0.31 s (SW-1404), where the library files and `Aoc.Common`
  stay below the day's mark. That gap is my best guess at the
  library-reload share [estimated].
- Per declaration **[measured, Oct]** (docs/proposals/language-server.md
  §4): of 690 AoC declarations the median takes 0.1 ms, 90% under 4 ms and
  99% under 100 ms. The heaviest namespaces are proofs: Year2025 Day04 and
  Day02 Proofs at 1.37 s and 0.95 s. `Fmt.HangProofs`: 646 ms elaboration
  plus 99 ms kernel after a one-line edit
  (docs/proposals/elaborator-reuse.md §4, **[measured, 24 Nov]**). So
  within a big proof namespace, most of the time goes on declarations the
  edit didn't touch.

### 2.4 SW-1404: AoC days as project files

The ticket (5 Nov) says the playground opens AoC days as lone files.
Today's page gives the server the whole project when it loads a day
(`giveServer`, `web/index.html:2308`, `3403-3411`), and the SW-3071 and
SW-3113 profiles were run in project mode. So SW-1404 may already be done
in part [read; not run]. Its lane should first check which path a
`#aoc/2025/day02` landing takes. This design assumes project mode for AoC.
The lone-file path stays for examples and shared programs, which stages 3
and 4 also serve: a `LiveFile` is a one-namespace project.

## 3. The end state

What an edit invalidates, at each level, and what is kept:

| Level | Changed | Re-done | Kept as is |
|---|---|---|---|
| Project | a file's text | its namespace N and N's dependants (by import, `dependents`) | every other namespace, never rewound |
| Namespace N | a declaration's tokens | changed components, and every component after the first whose interface hash moved | components before the first change in check order |
| Namespace N | only proofs (interface unchanged) | the edited components | the rest: before it kept, after it replayed from memory |
| Library | nothing | nothing | library files, in a layer below the project |

Dependants of N are always re-admitted: they hold N's declarations by
index, and N's are new. With N's interface digest unchanged, they replay
from the check cache (SW-4707) rather than elaborate. Making them survive
in place would need ids that outlive a rewind. Not worth it while a
replay is ~5 ms a namespace natively [measured, 13 Nov: 1.9 s / 280 in
the browser].

### 3.1 Namespace level: the focus on top

**Invariant.** The session's steps are `[base] [U…] [cone]`. The *cone* is
the namespaces of the open (focused) files, the namespaces that depend on
them, and what those need that isn't already in `U` (the same closure
`Scope` computes, `live.rs:671-680`, `907-912`). `U` holds everything else
checked, in any order the imports allow, and none of it uses the cone.

**An edit inside the cone** rewinds to the first changed step in the cone,
never into `U`. It re-checks from there: the edited namespace first
(publish), then its dependants. Nothing in `U` is replayed.

**The sweep** (checking the rest of the project in the background) goes
*under* the cone. When typing pauses, the checker rewinds the cone, which
costs nothing (`rewind` is a truncate), adds sweep steps on top of `U` one
at a time, then puts the cone back. An edit that arrives mid-sweep is
served first: the cone goes on top of what the sweep reached, is checked
and published, and the sweep resumes under it at the next pause. Swept
steps are never lost, as none uses the cone. Putting the cone back is a
check-cache replay where its namespaces are clean (written after their
first check). A namespace with errors is elaborated again: 0.1-1 s for an
AoC namespace, in idle time.

**Moving the focus** to a file whose namespace M is in `U` rewinds to M:
the steps of `U` above M and the old cone go. M's cone is checked and
published, then the dropped part of `U` goes back under it at the next
pause. That replays at most the project once per focus move, never once
per edit (a project-wide replay was ~3.5 s natively [estimated from
32% of 5.1 s plus answers]). Moving within the cone (Day02 to Day02.Proofs)
drops nothing new.

**Why not a non-linear session.** Removing one namespace's declarations
from the middle while keeping later ones would need stable ids with holes
in the kernel's environment, and every side table keyed by unit. It would
also need library files loaded inside a step hoisted out of it, since a
later step may have used them (SW-5417 found exactly such cross-step
library loads). For the steady state it gains nothing over the cone
invariant: both re-do only the cone per edit. It only saves the replay at
a focus move. The design's call: keep the stack, and order it.

**Cancellation.** Unchanged in kind: a step is cancellable through the
session's flag (`rewind.rs:132-160`; in the browser through the shared
edits counter, `web/lsp-worker.js:17-21`), and a cancelled step is
rewound and planned again (`live.rs:1226-1233`). The sweep is cancellable
at each step. The cone is put back before any sweep step after an edit,
so an edit waits for at most one sweep step: a replay, a few ms natively.

**The playground's scope.** With the cone on top, the sweep no longer
slows edits; it only costs CPU, battery and the first check's download.
Whether the playground sweeps the whole AoC project at all is
decision 1 (§5).

### 3.2 Answers per step

- Each `Step` records the range of the elaborator's navigation tables it
  added, as it does for definitions and data types (`live.rs:527-542`).
  `navigation_index_for` takes ranges instead of walking everything
  (to verify: the tables are appended per step; `nav.rs:936`).
- `answers` covers the steps checked since the last answers, and the files
  their records touch (the generated-symbol case in §2.2), not every
  file. The LSP keeps every other file's answers as stored
  (`WorkspaceNav::store`, `lsp/src/lib.rs:4660-4700`).
- Nothing else goes stale: a kept step refers only to steps below it,
  which are kept too (the stack's prefix property), so its targets,
  hovers and types still hold. Find-all-references already gathers across
  files at query time.
- The focus publish answers the cone's files. The final publish answers
  the sweep's steps since then. No step is indexed twice.

### 3.3 The library layer

Library files depend only on library files, and a namespace's result
doesn't depend on which other library files happen to be loaded
(parallel-checking.md I1, enforced by `library_reach`,
`crates/elab/src/auto.rs:1400`). So keeping them loaded across a rewind
can't change a result.

The change: when a step (or a `LiveFile`) is rewound to be checked again,
first load the library files its last check loaded, then take its mark.
They then sit below the mark, and later edits keep them. A file the edit
newly needs is loaded inside the step once, and hoisted on the next
re-check. This serves SW-1382's lone file and a focus namespace's own
library loads alike.

### 3.4 Declaration level: re-elaborate only what changed

This is language-server.md §4.2 ("level 2"), made concrete with two things
built since: sealed theorems (D3722, `docs/core.md` rule 6: nothing
outside a theorem sees its proof) and interface hashes
(`hash::interface_hash`).

1. **Components.** `elaborate_module` already works in three steps: the
   names, the dependency graph, then the components in check order
   (`crates/elab/src/module.rs:5-30`). The session takes a mark before
   each component as well as before each namespace. These are journal
   marks, as now, so they are cheap: language-server.md §3.4 measured a
   rewind at 40-100 µs.
2. **What is unchanged.** A component is *unchanged* if its tokens are the
   same, ignoring positions. The namespace's *header* (its imports, its set
   of top-level names and kinds, its instances' signatures) is compared
   first. If the header changed, the whole namespace is re-checked, as
   today. That covers the hidden dependencies §9 of language-server.md
   worried about: names, instances, `auto`'s eligible lemmas.
3. **Plan.** In the new check order, keep the components before the first
   changed one, rewind to that mark, and elaborate the changed ones. For
   each component after that point:
   - if it is unchanged and every component re-elaborated so far kept its
     interface hash, *replay* it from a capture taken before the rewind;
   - otherwise elaborate it.

   So a proof-body edit (interface hash unchanged) elaborates one theorem
   and replays the tail. A statement edit elaborates from there on. Later,
   if measured worth it, this could be refined with the dependency graph:
   keep replaying what doesn't reach the moved interface.
4. **Capture.** Before the rewind, the tail's components are encoded as
   the check cache encodes a unit (`crates/elab/src/cache/mod.rs`). The
   encoding refers to declarations by path and expected hash, and keeps
   spans as (file, byte range). Decoding applies the edit's offset map, so
   replayed spans land where the text now is. This answers §4.2's
   "positions are the hard part" without touching every table: positions
   are shifted at one boundary, decode.
5. **Cache.** The namespace's entry is written as today once the step
   ends. Its contents are all kernel-checked in this session (below), and
   its key covers the full text.

**Cancellation.** A cancel rewinds to the mark of the running component,
not of the whole step. The finished components are judged by the next
plan like any others, and an unused capture is reused if the next plan
still matches it.

### 3.5 Soundness: nothing the kernel accepts depends on a skipped re-check

Three facts carry it:

- **Prefix.** The session only ever rewinds to a mark. So every
  declaration in the kernel's environment was admitted against exactly
  the declarations below it, which are still there, and nothing kept can
  refer to something removed. Every level above keeps this: cone
  ordering, library hoisting (it only loads earlier) and component marks
  all go through `mark`/`rewind`.
- **What's admitted.** Elaborated components go through the kernel as
  now. Components replayed from the in-memory capture go through the
  kernel's full check again, not the trusted path, if decision 2 is
  taken as recommended. This is the "carried over, checked again by the
  kernel" path the check cache already has (`namespace_rechecked`,
  `cache/mod.rs:285`; `live.rs:1099-1100`). Namespaces replayed from the
  check cache keep the cache's existing trust rules
  (docs/proposals/check-cache-trust.md); this design adds no new trusted
  path.
- **What's skipped is only elaboration.** The incremental logic decides
  what to *elaborate* again, never what the kernel accepts. If its
  unchanged-check misses an input (an instance it didn't know a
  component used, say), the result is a term the kernel still checks, but
  one a fresh check might have elaborated differently: a fidelity bug
  (wrong hash, a diagnostic missing), not an unsound acceptance. A proof
  whose text changed is always re-elaborated, because its tokens differ.

Fidelity is pinned by a differential test: random edit sequences applied
to a live project, comparing every step's diagnostics and every
declaration's full hash with a fresh `check` of the same texts. It
extends `crates/driver/tests/projects/rewind.rs`, with a fuzz mode for
Overmind.

## 4. Stages

Estimates are in agent time, from past actuals. SW-2915, the last plan
reorder, and SW-5417, a reachability change in `live/trial.rs`, each took
under an hour on Opus (SW-5417: 35 min against an estimate of 60).
SW-3113's measuring lane took 29 min on Sonnet. Each stage's numbers go
in its ticket.

| # | Stage | Model, est. | What the user sees | Measure first |
|---|---|---|---|---|
| 0 | Re-measure today: the SW-3071 profile test (`docs/reviews/SW-3071-profile-test.rs`) at 256 MiB and at 512 KiB stack. Per phase: replay, answers, re-elaborate, library loads inside the focus step. Then a proof-body edit in the middle of `Aoc.Year2025.Day02.Proofs` and `Fmt.HangProofs`, timed per component. | Sonnet, 30 min | nothing | (this is the measuring) |
| 1 | The focus on top (§3.1): `plan_steps` and the LSP's sweep scheduling. Fix the stale module doc (F1). | Opus, 50 min | An edit in an opened AoC day re-checks only that day's namespaces: 5.1 s to about 0.3-0.5 s natively, and in the browser from tens of seconds to a few [estimated] | stage 0's replay share |
| 2 | Answers per step (§3.2) | Opus, 40 min | Hover and go-to-definition ready sooner after each edit; the ~21% (2.1 s in the browser) goes | stage 0's answers share, after stage 1 |
| 3 | The library layer (§3.3), for `LiveFile` and focus steps | Sonnet, 30 min | A program on its own (examples, shared links) re-checks faster: toward the 0.31 s a day takes in a project, from 1.46 s [estimated] | stage 0's library share |
| 4a | Declaration level, the prefix part (§3.4 items 1-3 without replay): keep the components before the first change | Opus, 60 min | An edit near the end of a long file re-checks only the end | stage 0's per-component times |
| 4b | The in-memory capture, replay with remapped spans, and the differential test (§3.5) | Opus, 90 min, then an Opus review (it generates kernel admissions) | A proof edit in a long proof namespace costs that proof plus a replay: Day02 Proofs about 0.95 s to 0.1-0.3 s [estimated] | 4a's numbers in use |
| 5 | **Done (SW-5433, D3845 yes):** Playground scope: an LSP option (`openScope`) to check only the open files' cones, and a "Check whole project" button | Sonnet, 30 min | Landing on a day checks the day, not 290 namespaces; much less CPU and download | SW-3061's first-check number |

Order: 0, then 1 and 3 in parallel (they touch different code), then 2,
then 4a and 4b. SW-1404 (§2.4) goes before stage 5, and its first step is
to check whether it's already done. SW-3061 (the AoC check-cache bundle)
shrinks under decision 1: a landing then needs only `Aoc.Common`'s and
the day's entries, so the bundle could be fetched per day. SW-5396 is
independent.

**Reuse of SW-5417.** Stage 1's cone is the `Scope` closure
(`dependents` then `closure`, `live.rs:1552-1566`) that SW-5417's targeted
`lint --fix` and rename already use. SW-5417's other lesson, compare only
a namespace's own declarations (library loads move between steps),
applies to the differential test in §3.5: compare by namespace, with
library declarations left out.

## 5. Decisions for Matt

**Decision 1: does the playground check the whole project in the
background?**

- *Problem.* A visitor who lands on `#aoc/2025/day02` starts a check of
  all ~290 AoC namespaces: 112 s of CPU in the browser on 13 Nov
  [measured], perhaps 25-35 s once SW-3061's bundle lands [estimated
  there]. With stage 1 this no longer slows their edits, but it still
  costs their CPU, battery and download. Its only visible result is
  errors in files they haven't opened.
- *Options.* (a) Keep the whole-project sweep. (b) Check only the open
  files, what uses them and what they need; a whole-project check on a
  button. (c) As (b), then sweep the rest after a long idle (say 30 s).
- *Recommendation:* (b). The native editor (VS Code) keeps the full sweep.
  There the problems panel uses it, and the cache on disk makes it cheap.

**Decision 2: in a declaration-level re-check, are the components replayed
from memory checked again by the kernel?**

- *Problem.* After a proof edit, stage 4b replays the declarations after
  it from a capture taken a moment before. They could be admitted on
  trust, as check-cache hits are, or checked again by the kernel.
- *Options.* (a) The kernel checks them again: about 15% of their first
  cost (kernel 99 ms against elaboration 646 ms on `Fmt.HangProofs`
  [measured, 24 Nov]). "Everything in this editing session that didn't
  come from the disk cache was checked by the kernel here" stays true.
  (b) Trusted, as a cache hit: cheaper, but a second trusted path.
- *Recommendation:* (a). Move to (b) only if stage 4b's numbers show
  the kernel time matters.

**The design's own calls** (the orchestrator may revisit): keep the
stack and order it, rather than a non-linear session (§3.1). No
in-memory early cutoff for dependants: they replay from the cache by
digest (§3). Answers per step, not a persistent incremental index
structure (§3.2). Replaying a sealed proof's tail, rather than a kernel
operation that swaps a theorem's proof in place: that would be a kernel
change, needs a bounded environment, and a later note can take it up if
4b's numbers ask for it. The namespace's cache entry is written after a
partial re-check (§3.4 item 5).

## 6. Findings

- **F1.** `live.rs:5-13`, the module doc, describes the order before
  SW-2915 (settled steps first). The code (`live.rs:1602-1621`) checks the
  edit first. Fix in stage 1.
- **F2.** The playground sets no `sweepQuietMs`
  (`lsp/src/lib.rs:616-619`; none in `web/`), so its sweep starts the
  moment a focus publish ends. Until stage 1, a quiet of a few hundred ms
  would save the browser's replay on every keystroke burst. A one-line
  fix, worth doing now.
- **F3.** SW-1404 may be partly done already (§2.4).
- **F4.** SW-3113's instrumentation (`window.editor.stats.phases`) is
  merged (`web/lsp-worker.js:224-252`), so stage 0 can read browser
  phases from the existing browser test.

## 7. Risks and what I didn't check

- That the elaborator's navigation tables are appended per step, so a
  step's range is contiguous (§3.2). If not, stage 2 adds a per-step
  marker.
- Lifted `match` helpers and generated equations that belong to a
  component must move with it in the capture. I4 (local names,
  parallel-checking.md) says their names are scoped to their owner, which
  makes this workable; not verified for equations.
- The header comparison in §3.4 must cover every module-wide pre-pass:
  derived instances, records' generated declarations, tests' registration.
  Stage 4a's first job is to list them from `module.rs`.
- Every number in §2 predates the work of the last two weeks. Stage 0
  decides whether stage 2 or 3 is still worth doing.
