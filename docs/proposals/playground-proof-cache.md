# What the playground's shipped AoC check cache should hold (SW-5651)

**Status:** design note, 3 December 2026, for Matt's decisions. Nothing is
built. Questions are D3898 and D3899, at the [end](#8-decisions-for-matt).
A paper lane: I read the code at `d732b33c4` and the playground build that
was sitting in the main checkout's `web/pkg` (built 2 Dec, 21:46 to 21:54),
and ran nothing. A claim with a file:line is one I read; **[inferred]**
marks reasoning I didn't confirm.

## 1. In short

**The benefit.** Someone who follows a link to a day's proofs should see
them marked as proved within a second or two, not wait 35 s while their
laptop re-proves what the site's build already proved with the same
compiler.

**The surprise.** The ticket says no day's proofs are shipped. As far as I
can tell from the code and from the build on disk, that is not so: the
build already checks the whole project and ships **79 of the 81 proofs
namespaces**, in per-day files, and the page already fetches the opened
day's file. What is wrong is that nothing makes this *reliable*:

1. **A cache built for different sources is silently useless.** Every
   entry's key covers the list of all the project's namespaces
   (`crates/driver/src/project.rs:899-905`). Add one day (2026 day 3
   arrived at 08:10 today, `9fb467867`) and every one of the 321 shipped
   entries misses, unless the cache is rebuilt with the sources. Nothing
   reports it: the page just checks everything. I think this is what the
   SW-5647 lane saw **[inferred]**: its 35 s for `Aoc.Year2024.Day06.Proofs`
   fits a cache from last night beside sources from this morning.
2. **A namespace that fails in the build is silently left out.** Only
   namespaces without errors get an entry (`crates/elab/src/cache/mod.rs:59`,
   D284). The build prints a count and passes. Today two proofs namespaces
   are missing in Chrome's cache and six in WebKit's (§3).
3. **No test opens a proof file and asks whether it was replayed.** The
   two cache tests look at `Aoc.Common` and the day's program
   (`web/tests/browser.mjs:759`, `:777`).

**The recommendation.** Keep today's design (the whole project checked at
build time, one cache file per day, the page fetching `common` plus the
opened day), and make it dependable: the build fails when a namespace has
no entry, the page says when its cache didn't fit, and a browser test
opens a proofs file and requires a replay. Three small stages, about two
hours of lane time in all. No change to what is downloaded on landing.

**Before anything else**, stage 0 confirms the premise on a fresh build,
since I could not run one (§7).

## 2. What the build does today

`web/bundle-aoc-cache.mjs` starts a language server in the page's own
WebAssembly, adds the AoC project, opens the first day's file and ticks
until the server has nothing left (`:72-81`). It keeps every namespace
entry the server writes (`:67-69`) and groups them by day (`:38-41`).

The ticket reads this as "checks only `days[0].open` and its imports".
But the limit to open files is an option the *client* turns on:
`Options::open_scope` is `false` by default (`crates/lsp/src/lib.rs:545`)
and is set only from `initializationOptions.openScope`
(`crates/lsp/src/lib.rs:632-637`). The page sends it
(`web/editor/src/editor-entry.js:486`, `web/index.html:3459`); the build
script's `initialize` sends no options (`web/bundle-aoc-cache.mjs:75`),
and the web crate's own defaults don't set it (`crates/web/src/lsp.rs:240-247`).
So the build's server checks the whole project, as VS Code's does.

The build on disk agrees. It was made a day after SW-5433 merged:

| | Chrome (`aoc.cache`) | WebKit (`aoc.cache.webkit`) |
|---|---|---|
| Files | 80 days + `common` | the same |
| Entries (namespaces) | 321 | 317 |
| Of them, `…Proofs` | 79 | 75 |
| Size, gzipped | 8.86 MB | 8.52 MB |

All measured from `index.json` and the files. The source then had 323
namespaces (325 now, with 2026 day 3's two).

The page side is also in place: on opening a day it fetches
`common.cache.gz` and that day's file and hands the entries to the server
before the first check (`web/index.html:3586-3623`, called at `:2435`);
the server puts them in the project's store even if the project is already
loaded (`crates/lsp/src/lib.rs:3852-3860`).

## 3. What is missing, measured

**Namespaces with no entry** in last night's build:

- Chrome and WebKit: `Aoc.Year2026.Day01.Proofs` (the cost proof that runs
  out of depth, SW-5650) and `Aoc.Year2024.Day22.Proofs` (no ticket that I
  know of; it presumably fails the same way under the worker's limits
  **[inferred]**: `stitchwort check` on the desktop passes it, or the
  rolling check would have said).
- WebKit only, whose stack guard is smaller: the proofs of 2018 day 6,
  2020 day 16, 2021 day 16 and 2024 day 4.

For a reader these are the worst cases, not the cheapest: a proof that
fails in the build fails the same way in their browser, after a wait. The
build knows and says nothing.

**What a day costs to download.** A day's file holds its program, spec,
tests and proofs:

| | gzipped |
|---|---|
| `common.cache.gz` (Aoc.Common, its tests and proofs) | 484 KB |
| A day's file: median | 98 KB |
| A day's file: largest (2018 day 3) | 295 KB |
| A day's file: smallest with proofs | about 29 KB |
| For comparison: the compiler | 17.3 MB before the host's compression |
| The library's cache | 6.1 MB |
| The AoC sources archive (SW-5647) | 4.2 MB before compression |

Proofs are 66% of the cache's bytes before compression (24.1 of 36.5 MB;
programs 6.5, tests 4.3, specs 1.6), and 68% of the project's source text.
So leaving proofs out of a day's file would save about 65 KB on a median
day **[estimated]** from the 66%.

**What it saves.** 65 KB is about a twentieth of a second on a 10 Mbit/s
line. Against it: 35 s for 2024 day 6's proofs (the SW-5647 lane's browser
figure), and 53.5 s of server time in a minute for the whole project in
SW-5433's measurement. SW-3061 measured 2024 day 13's first check going
from 19.5 s to 4.2 s with the day's file. Shipping the proofs is not a
close call.

## 4. The designs

**A. One file per day, proofs included, made dependable (recommended).**
What exists, plus the three guards of §6. A day link downloads `common`
and its own day: about 0.6 MB on a median day, two requests.

**B. One archive for the whole cache, like the sources.** SW-5647 put the
806 source files in one archive because 806 requests through the service
worker took minutes. The cache never had that problem: it is two requests
per day. One archive would make every visitor download 8.9 MB to read one
day, 15 times what they need. Rejected.

**C. Ship only what the landing file imports; proofs are checked in the
tab.** This is what the ticket believed was happening. It saves about
65 KB a day and costs up to 35 s of the reader's CPU per proofs file, and
it makes the page's first impression of a proved program "checking…".
Rejected.

**D. Build each day's cache in its own server, with the page's open-file
setting.** It would make the build's keys match the page's by
construction. But they already match: a key holds the namespace's text,
the namespace list, the config and its dependencies' digests
(`crates/elab/src/cache/mod.rs:1299-1320`), none of which depends on how
much else the server checked. It would cost 81 server starts for each of
the two stack guards. Rejected.

**How other systems do it.** Lean ships `.olean` files for Mathlib through
`lake exe cache get`, keyed by a hash of each file and its imports, so
users replay rather than re-elaborate; a stale cache there is also "not
wrong, only unused", and the tool says how many files it had to rebuild.
That last part, saying so, is what A adds here. (From memory, not checked
against Lean's docs today.)

## 5. The trust story

What a reader can rely on when a proof is replayed rather than checked in
their tab:

1. **The same compiler checked it.** An entry is used only if it was
   written by this exact build of the compiler against this library
   (`usable`, `crates/elab/src/cache/mod.rs:680-691`: the stamp's compiler
   and library interface must equal the running one's). The playground's
   in-memory projects turn off the looser "another build wrote it" route
   (`crates/lsp/src/source.rs:308-310`, used at `crates/lsp/src/lib.rs:5238`)
   **[inferred]** that this is the implementation the web crate's `Memory`
   uses.
2. **For exactly this text.** An entry is found only under a key that
   hashes the namespace's files (names and text), every namespace name in
   the project and `stitchwort.yaml` (`crates/driver/src/project.rs:891-921`),
   then the entry format, the modes and limits (`Options::cache_key`,
   `crates/elab/src/state/options.rs:165`, which includes the resource
   limits, so WebKit's smaller stack has its own cache) and each
   dependency's digest (`cache/mod.rs:1299-1320`). Edit a character of a
   proof and its entry no longer applies; the proof is checked in the tab.
3. **Only proofs that passed.** A namespace with any error gets no entry
   (D284, `cache/mod.rs:59`), and one checked with theorems skipped gets
   no key at all (`cache/mod.rs:1283-1285`). So a replay can only say
   "proved", and only of a proof the kernel accepted in the build.
4. **Damage is a miss, never a pass.** Every entry ends in a checksum of
   all its bytes; a wrong checksum, format, key or salt makes `open` refuse
   it (`cache/mod.rs:3877-3895`) and the namespace is checked as if the
   entry weren't there. The page drops a whole file whose records don't
   parse or that doesn't arrive (`web/index.html:3609`, `:3616-3619`). The
   test at `web/tests/browser.mjs:777` covers a file that isn't gzip. There
   is no path by which a bad entry marks something checked **[inferred]**
   from reading `open`, `usable` and the store; `docs/proposals/check-cache-trust.md`
   makes the fuller argument.

What it does **not** give: a replayed proof is not re-run by the kernel in
the reader's tab (D1660: a hit skips the kernel). The checksum guards
against accidents, not against someone who can change the files the site
serves; but that person could change the compiler too. So the honest
statement is: *a replayed result is as trustworthy as the page's own
compiler, because the same compiler, served from the same place, produced
it.* "Check whole project" does not change that today: it replays what it
has and checks the rest.

This is replay, not skipping: every theorem shown as proved was checked by
the kernel of this compiler build, on this text. D3899 asks whether the
page should say which results were replayed.

## 6. The change

**6.1 The build fails when the cache is incomplete.** After its check,
`bundle-aoc-cache.mjs` compares the namespaces it has entries for with the
namespaces the bundled sources declare, and exits non-zero listing the
missing ones, each with its first error. That stops a deploy that would
publish a failing or slow proof (D3898). It needs the diagnostics the
server already publishes during the build's check; the script ignores
them today (`:74-81`).

Known exceptions go in a short list in the repo
(`web/aoc-cache-expected-missing.json`: namespace, browser, ticket), so
WebKit's four don't block every deploy while their fixes are scheduled,
and so the list is visible. An entry that is listed but now present also
fails the build, so the list can't go stale.

**6.2 The page says when its cache didn't fit.** After a day's first
check the page already has the counts (`stats.shipped`, and the server's
replayed and written counts used by the test at `browser.mjs:759`). When a
day's file was fetched and none of its entries was used, the page logs one
console warning ("the shipped check cache doesn't match these sources;
checking here") and records it in `stats`. That turns a silent 35 s into
something a test and a person can see. No visible UI unless D3899 says so.

The local build needs the same protection: `task web:aoc-cache` exists to
rebuild the cache alone (`Taskfile.yml:1190-1194`), but
`bundle-projects.sh` can be run alone too, leaving new sources beside an
old cache. `index.json` gets a hash of the sorted source list and texts it
was built from; `write-version.sh` (which every path runs last) fails if
that hash doesn't match the bundled sources.

**6.3 A browser test opens a proofs file.** Open a day with real proofs
(2025 day 2: its files are already used by tests at `browser.mjs:2369`),
open `Proofs/Part1.sw`, and require that the proofs namespace was replayed
and that zero namespaces were written (checked from scratch). With the
day's cache file overridden to "none", the same steps must show it
written: the test fails without the cache.

**6.4 "Check whole project" fetches the rest (my call, §9).** The button
checks all 325 namespaces; with only `common` and one day restored, about
320 of them are checked in the tab, which SW-5433 measured at over 53 s.
On the button the page first fetches every day file it hasn't got
(8.4 MB), restores them, then sends `stitchwort/checkProject`. The person
asked for the whole project, so the download is theirs to spend; the
progress line says "Downloading the project's check results" first.

**What it should do, and how we'd know.** Opening any day's proofs file
shows its status in the time a replay takes (SW-3061's 4.2 s landing,
well under a second for a later file); 6.3 proves it per build. A deploy
with a proof that fails in the browser stops with its name. A mismatched
cache is one line in the console instead of a mystery.

**What it costs.** Build time: nothing new. The cache step is already the
whole project checked twice; from the files' timestamps last night about
2 min for Chrome and 3 min for WebKit on Speedwell (minute resolution;
SW-3061's note says +5 min). The deploy workflow has no step of its own
for it: `nix build .#playground` runs the script (`flake.nix:334`,
`.github/workflows/playground.yml:49`), on a 4-vCPU runner, single
threaded, so expect a similar 5 to 10 min there **[estimated]**; the
workflow is manual (`playground.yml:8`). The comparison in 6.1 is
milliseconds.

**What it rules out.** Deploying while a shipped proof fails in the
browser, without first writing it on the exceptions list. I think that is
the point.

## 7. Stage 0: confirm the premise

I could not build. One build lane should, before the rest:

1. Run `task web:pkg` on current `main`, and read
   `web/pkg/projects/aoc.cache/index.json`: does `2024-day06` list
   `Aoc.Year2024.Day06.Proofs`? (Last night's does.)
2. Fetch the deployed site's `pkg/projects/aoc.cache/index.json` and
   compare.
3. Open `#aoc/2024/day06`, then `Proofs/…`, with the cache matching, and
   time it.

If step 1 shows proofs missing wholesale, §2 is wrong somewhere (most
likely in how the server's tick loop ends since SW-1382's focus-first
ordering, `bundle-aoc-cache.mjs:81`), and 6.1's gate is then the fix's
test as well: it fails on exactly that.

## 8. Decisions for Matt

**D3898: should building the playground fail when a shipped namespace has
no cache entry, apart from a short list of known exceptions kept in the
repo?** The problem: a proof that fails or runs out of depth in the
browser is published without anyone being told; today that is 2 proofs
namespaces in Chrome and 6 in Safari. The change: the build stops and
names them. What it does: a broken proof on the site becomes a failed
deploy, and the exceptions list is the visible record of what Safari
can't yet check. [rec: yes; the deploy is manual, so this blocks no
merges, and it is the only place the browser's limits are tested against
every proof.]

**D3899: should the page say when a result was replayed from the site's
build rather than checked in the tab?** The problem: "proved" looks the
same either way, and a careful reader may wonder how 2,000 lines of proof
were checked in half a second. The change: one quiet line under the Check
tab's status, for example "Checked when this site was built, by this same
compiler. Edit the file to check it here." What it does: the trust story
of §5 in a sentence, where the question arises. [rec: yes, as one line of
text, no new control; a "re-check here" button can wait until someone
asks.]

## 9. Calls I made

- Per-day files stay; no merge with SW-5647's archive (§4 B).
- Proofs stay in the day's file rather than a file of their own: 65 KB a
  day isn't worth a third request or a second moment of "checking…".
- "Check whole project" downloads the remaining cache files first (6.4).
- The exceptions list is a JSON file beside the script, checked both ways.
- The staleness hash lives in `index.json` and is checked by
  `write-version.sh`.

## 10. Tickets to file

In order. Stage 0 gates the rest; 1 to 3 are independent after it.

| # | Stage | Model | Est. | Targeted tests |
|---|---|---|---|---|
| 0 | Confirm on a fresh build that day proofs are in the cache and replay (§7); report the three numbers. If they are missing, find why the build's check stops early. Needs SW-5650 merged first, or day 1 clouds it. | Sonnet | 30 min (mostly the build) | browser: "an AoC day's first check replays the entries shipped with the page" |
| 1 | 6.1: the completeness gate and exceptions list in `bundle-aoc-cache.mjs`; 6.2's source hash in `index.json`, checked by `write-version.sh`. Decided by D3898. | Sonnet | 45 min | `task web:aoc-cache` passing with the list and failing with one entry removed; `task web:manifests` (the name at `Taskfile.yml:484`) |
| 2 | 6.3 and the page half of 6.2: the proofs-replay browser test (failing with the day's file overridden), and the console warning with its `stats` field. Absorbs SW-5651. | Sonnet | 45 min | the new test; the two cache tests at `browser.mjs:759` and `:777` |
| 3 | 6.4: the button fetches the remaining files, with progress. D3899's line, if yes, rides here. | Sonnet | 45 min | browser: "Check whole project checks…" (SW-5433's), extended to require zero namespaces written |

Separate findings, not stages of this:

- `Aoc.Year2024.Day22.Proofs` has no entry in either browser's cache: it
  presumably fails under the worker's limits. Needs a look like SW-5650's.
- WebKit can't check the proofs of 2018 day 6, 2020 day 16, 2021 day 16
  and 2024 day 4 under its stack guard.
- SW-5651's title and body should be corrected once stage 0 reports.

## 11. What I didn't cover

- Whether a file opened from the tree in a *different* day fetches that
  day's cache: `giveShippedCache` is called when a day is opened
  (`web/index.html:2435`); I didn't trace the tree's path. Stage 2 should
  check it.
- The roguelike, `sf/` and `book/` ship no check cache at all. The same
  script would serve them; not asked here.
- Actual build time on the GitHub runner: the workflow's logs would say.
