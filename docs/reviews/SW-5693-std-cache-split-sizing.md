# Sizing a split of the library's check results (SW-5693)

3 December 2026. Stage 5a of
[docs/proposals/playground-loading.md](../proposals/playground-loading.md):
how much of `std.cache.gz` an Advent of Code day needs, what loading only
that first would save, and whether the cache's entries can be replayed
that way. A sizing only: nothing in the product changed.

## 1. In short

**Recommendation: do stage 5b.** A day needs a third to a half of the
library's check results; loading only those first saves 46 to 61% of the
6.19 MB file, against the note's bar of a third.

| Day | Library files needed (of 135) | Inflated | Compressed | Saved on a first visit | At 10 Mbit/s |
|---|---|---|---|---|---|
| 2026 day 1 | 53 | 8.65 MB (34%) | 2.44 MB | 3.75 MB (61%) | 3.0 s |
| 2026 day 2 | 54 | 8.49 MB (34%) | 2.40 MB | 3.79 MB (61%) | 3.0 s |
| 2026 day 3 | 72 | 12.56 MB (50%) | 3.37 MB | 2.82 MB (46%) | 2.3 s |
| 2024 day 6 | 65 | 10.47 MB (41%) | 2.94 MB | 3.25 MB (52%) | 2.6 s |
| today: all | 135 | 25.35 MB | 6.19 MB | | |

The sizes are measured; the seconds are arithmetic on them (1.25 MB a
second), not a browser run. Of a first visit's 15.4 to 15.7 MB that is 18
to 25% fewer bytes before the day is live. With stage A (SW-5749, the
library's index after the diagnostics, estimated at 15.5 s to live), a
10 Mbit/s first visit should be live at about 12.5 to 13.5 s
**[estimated]**, inside the 15 s target with room. The rest of the library
arrives in the 2.3 to 3 s after that.

The entries allow it: each is found by a key worked out from the library's
text alone, refers to other files' declarations by name and hash, and
takes whatever definition ids are next when it is replayed. The CLI
already replays the library file by file, in whatever order a program
needs. One hazard needs a test before anything else is built (step-count
functions, §5.3), and the language server needs a real change: today it
loads every library file before it checks anything (§5.4).

Splitting costs nothing in size: 135 files gzipped one by one are 6.22 MB
against 6.19 MB for the one file (0.4% more).

## 2. Method

- **The artefact.** `web/pkg/std.cache.gz` from the SW-5689 worktree,
  built today at 13:20 from `524f21ccf` (compiler hash
  `4210b832fcc1a7de`), copied to scratch. The library's text at that
  commit is the same as at this lane's (`git diff` over
  `crates/elab/src/std` is empty).
- **Sizes.** A Python script reads the bundle as `LibraryBundle::decode`
  does (`crates/driver/src/check_cache.rs:782`): a magic line, the
  compiler, a count, then unit, key and entry for each library file, then
  the files left out (none). "Compressed" for a set of files is the sum of
  each entry gzipped alone at level 9, which is what a per-file split
  would serve. **[measured]**
- **What a day needs.** `stitchwort check --no-project-cache
  --timings=all` with one job on the day's four namespaces (the day,
  `.Spec`, `.Tests`, `.Proofs`), in `aoc/`, with main's release binary
  (built 13:34 today). A CLI session loads a library file only when
  something needs it, and `--timings` lists each one it loaded, so the
  list is the closure: the library files the day's namespaces and the
  namespaces they import (`Aoc.Common` and `Aoc.Common.Proofs` for 2026
  day 3 and 2024 day 6; days 1 and 2 import neither) reach, with
  everything those files need. Every file on every list has an entry in
  the bundle. **[measured]**
- **Not done.** No browser run, no build. The WebKit bundle
  (`std.cache.webkit.gz`) has the same 135 units and the same inflated
  size to the byte, so the table holds for it; I didn't size its entries
  one by one.

One assumption: the list comes from the CLI, whose entries are made
without navigation, while the page's are made with it (`+nav+ty`). Which
files a file needs is the library's file graph (`index.files[f].edges`),
the same in both, so the lists should be the same. Stage 1 of 5b checks
it in the page's own WebAssembly.

## 3. The entries

135 entries, one per library file outside the core (the 26 core files
load as one unit of their own and aren't in the bundle). 25.35 MB
inflated; the median entry is 74 KB inflated and 25 KB compressed, and
38 of them are under 10 KB compressed.

The twenty largest, with which of the four days need them (2026 days 1,
2, 3, then 2024 day 6):

| Library file | Inflated | Compressed | Needed by |
|---|---|---|---|
| `Float.Theory` | 2.16 MB | 496 KB | none |
| `Parse.Runs` | 1.96 MB | 275 KB | none |
| `Parse.Reads` | 1.25 MB | 224 KB | 2026 day 3 |
| `Doc.Touches` | 0.96 MB | 111 KB | none |
| `Map.Map` | 0.90 MB | 232 KB | all four |
| `Map.Spec` | 0.81 MB | 207 KB | all four |
| `Graph.Search` | 0.76 MB | 186 KB | day 3, 2024 day 6 |
| `List.SortLemmas` | 0.71 MB | 203 KB | all four |
| `Omega.Omega` | 0.62 MB | 101 KB | all four |
| `Doc.Places` | 0.59 MB | 148 KB | none |
| `Map.Raw` | 0.55 MB | 129 KB | all four |
| `Args.Args` | 0.50 MB | 107 KB | none |
| `Doc.Words` | 0.42 MB | 91 KB | none |
| `Parse.RunsChars` | 0.41 MB | 97 KB | none |
| `List.Membership` | 0.41 MB | 116 KB | all four |
| `Fail.Walk` | 0.41 MB | 52 KB | none |
| `Parse.ReadsChars` | 0.40 MB | 100 KB | 2026 day 3 |
| `List.Filter` | 0.40 MB | 119 KB | all four |
| `Set.Spec` | 0.38 MB | 111 KB | days 1, 3, 2024 day 6 |
| `Doc.Joins` | 0.35 MB | 102 KB | none |

What no day here touches is mostly `Float`, `Doc` (the pretty printer and
its proofs), `Args`, `Files` and the `Parse.Runs*` half of the parser.

How the four days overlap:

| Set | Files | Inflated | Compressed as one file |
|---|---|---|---|
| Needed by all four | 42 | 7.53 MB (30%) | 2.09 MB |
| Needed by any of the four | 81 | 13.23 MB (52%) | 3.55 MB |

So the days share a large common part, and one day's list is well under
the union. A single "AoC pack" for every day would be at least 3.55 MB,
and more once all the days are counted (I measured four of them); a list
per day is 2.4 to 3.4 MB.

## 4. What it costs today, and what a first load per day would cost

**Today** (SW-5688, measured on the deployed site): a first visit moves
15.4 MB (day 1) to 15.7 MB (2024 day 6), 12.3 s at 10 Mbit/s, of which
`std.cache.gz` is 6.19 MB, 5.0 s. It is fetched four or five times a
visit (once from the network), and its 25 MB are inflated and decoded in
three or four workers: the language server, the outline's worker, the
search worker and Run's. The language server then replays all 135
entries before its first check (`LiveProject::new_except`,
`crates/driver/src/live.rs:845`).

**With a list per day:**

| | Today | Day's list first | |
|---|---|---|---|
| Library results before live | 6.19 MB | 2.40 to 3.37 MB | measured |
| First-visit bytes before live | 15.4 to 15.7 MB | 11.6 to 12.7 MB | measured sizes, summed |
| Download at 10 Mbit/s | 12.3 s | 9.3 to 10.2 s | arithmetic |
| At 4 Mbit/s | 31 s | 23 to 25 s | arithmetic |
| Inflated and decoded in the language server before live | 25.4 MB | 8.5 to 12.6 MB | measured sizes; time not measured |
| Entries replayed before the first check | 135 | 53 to 72 | measured counts; time not measured |
| Time to live at 10 Mbit/s, first visit | 17.7 to 19.7 s (measured, SW-5688); about 15.5 s with stage A (estimated there) | about 12.5 to 13.5 s | estimated |

The compute side should gain too, on every visit, revisits included: less
to inflate, decode and replay before the first check, in each worker. I
have no browser figure for it. Natively, replaying a day's 53 to 72
entries takes 120 to 180 ms without navigation records; SW-5688's first
check has 1.2 s that no phase timer names, and replaying the whole
library is probably part of it **[inferred]**. I've counted none of this
in the estimate above.

The other workers gain more than the server. The outline's worker only
parses and needs no library results at all. Run's sessions load library
files on demand (`library_session`, `crates/lsp/src/lib.rs:3705`), so
they need the day's list and never the rest. Only the search worker needs
everything, and it starts after the first check.

What it adds: an index file (about 135 lines; 10 to 15 KB compressed,
estimated) and 53 to 72 small requests in place of one. Pages serves
HTTP/2, so they share a connection; the load-timing script's 40 ms a
request applies to each, in parallel. If the request count turns out to
matter, the files a day needs can be grouped (the 42 files every day
here needs as one pack), at the price of fetching the pack whole.

A side effect worth having: with a file per entry, a change to one
library file re-downloads only the entries whose keys it changes (that
file and those that need it), on a host that lets unchanged files stay
cached (the hosting question in SW-5688 §8).

## 5. Can entries be replayed independently, in the order needed?

Yes, with one hazard to test and one real change to the server.

### 5.1 Keys and stamps don't depend on other entries

- A library file's key is a hash of the format, the modes, the file's
  path and text, and the keys of the files it needs
  (`library_keys`, `crates/elab/src/cache/mod.rs:854`). It is worked out
  from the library's text (`std.bundle`), which the page has whole,
  before any entry is read. So the server can ask a store for any file's
  entry without having the others.
- The stamp names the compiler build, the core and the library's index of
  names (`library_interface`, `:1248`), again from the text, not from
  entries.
- The bundle's own id (`LibraryBundle::content_id`) covers every entry,
  and is used only as the key of the search worker's kept session. A
  bundle that grows needs that id to come from the index file instead.

### 5.2 Dependencies and definition ids

- An entry refers to another file's declarations by full path and content
  hash, "never by load-order ids" (the module's own doc, `:12`). The
  files it needs are loaded first: `load_libraries` puts the closure in
  dependency order (`crates/elab/src/library.rs:1346`).
- Its own definitions are written as offsets from a base, and replay sets
  the base to the kernel's next free id (`admit_replayed`, `:4809`;
  `base_defs + i`, `:3969`). That is the contiguous range SW-5727 noted:
  one entry's declarations sit together, wherever the entry lands. It
  constrains nothing about the order of entries, only that one entry's
  replay isn't interleaved with another's, which it never is.
- This is exercised every day: a CLI `check` of a day replays 53 of the
  135 files, in the order the day needs them, from entries written by
  other runs in other orders.

### 5.3 The hazard: step-count functions

A definition's step-count function (`f.time`) is made by the first unit
that names it, which need not be `f`'s file, so which entry holds it
depends on what the writing session had loaded (the module doc, `:65`;
SW-5727). Replay handles the two cases: an entry that depends on one not
made yet has it made first, and an entry that *holds* one already made is
a miss, so the file is checked in the tab instead.

The bundle is written by a session that loads all 135 files in canonical
order. If a day's list loads file E, which uses `f.time`, without file H,
the earlier file whose entry holds it, then E's replay makes `f.time`,
and when H arrives with the rest, H's entry misses and H is elaborated in
the browser: slow, and under the worker's limits. A cache directory heals
this by rewriting H's entry; the shipped bundle is read-only.

I didn't test whether any of the 135 entries is in this position. It is
cheap to find out and cheap to fix, so it is stage 1 of 5b: a native test
that, for each day's list, loads the list from the bundle and then the
rest, and expects 135 hits and no misses. If it fails, the bundle's build
rewrites the offending entries the way a cache directory would (load in
the split order once and keep what is rewritten), or the list for a day
is widened to include H.

### 5.4 The server loads the whole library first, on purpose

`LiveProject::new_except` loads every library file before its first mark,
"so that rewinding never unloads one": loaded on demand, a library file
would be replayed again each time the namespace that uses it is
re-checked (140 ms against 30 ms for a re-check, its comment says). So
the design note's guess that the server "already checks the library only
on demand" is wrong for projects, and 5b is not only a change of
packaging: the server has to start with part of the library and take the
rest later.

Two more things in the server read the whole library: the library's
navigation index (SW-5749 moved it after the first diagnostics), and
checking anything that has no entry, since which library files an edited
namespace needs is only known by elaborating it.

## 6. Stage 5b: a design in outline

**The artefact.** `pkg/std.cache/` (and `std.cache.webkit/`): one
gzipped file per library file's entry, and `index.json` with the
compiler, and for each unit its key, size and the files it needs. The
AoC cache's `index.json` gains, for each day, the library files its
namespaces' replay needs (their closure), recorded by the build that
makes the day's entries.

**The page.** It knows the day from the link before the compiler has
arrived, so it fetches the day's list beside the compiler, and hands the
entries to the workers as they do today for the day's own entries. When
the day is live it fetches the rest at low priority.

**The server.** Three rules:

1. A project starts with the library files it is given a list for,
   loaded before the first mark as now. The day is replayed on top of
   them.
2. Nothing is elaborated against a partial library. If a check would
   have to elaborate a namespace (an edit, a missing or stale entry, a
   day with no list), it waits for the rest. So a missing entry is never
   mistaken for "check this library file in the tab".
3. When the rest arrives, at an idle moment the server goes back to its
   base, loads the remaining files, marks the base again and replays the
   day (0.5 to 0.75 s today). The library's index and library-wide
   answers are built after that.

What the reader sees: live 2.3 to 3 s sooner; for the few seconds after,
answers that need the whole library (references into library files,
names from files the day doesn't use) are not there yet, and an edit made
in that window is checked when the rest lands. The page should say so in
the status, as it does while the compiler loads.

**Stages**, in agent time. The note gave 5b 90 minutes on Opus; with the
server change it is nearer three hours across models.

| # | Stage | Model | Est. | Tests |
|---|---|---|---|---|
| 1 | **Split-order replay test** (§5.3): for a list of library files, load them from a bundle, then the rest; every entry hits. Fix the bundle's build if any doesn't. Also confirms the CLI's lists are the page's (§2). | Opus | 30 min | the new test, by name |
| 2 | **The build writes the split**: `bundle-std-cache.mjs` writes `std.cache/` and its index beside today's file (kept until stage 4 lands); `bundle-aoc-cache.mjs` records each day's library list; a `LibraryBundle` that takes entries in parts, with an id from the index. | Sonnet | 40 min | `LibraryBundle` unit tests by name; the build run once |
| 3 | **The server starts with part of the library** (the three rules above), in `crates/driver` (`LiveProject`) and `crates/lsp`. | Opus | 60 min | new native tests: a day replays with only its list; an edit before the rest waits; after the rest, answers equal a whole-library session's |
| 4 | **The page and workers**: fetch the list first and the rest after live; Run's worker takes the list only; the outline's worker none; the status wording. Remove the one-file bundle. | Sonnet | 45 min | the std-cache browser tests by name; a new one: a day link is live before any library entry outside its list is fetched |
| 5 | **Measure**: `task web:load-timing` on a local build, first visit and revisit, before and after. | Sonnet | 20 min | none: it is the measurement |

Stage 3 is where the risk is; stages 1 and 2 are safe to do first and
tell whether the hazard in §5.3 is real.

## 7. The library's navigation index in the same artefact (SW-5784)

It fits the split's directory, not the entries. The index is built from
all 135 files' navigation records (references to a library name can be
in any library file), and is wanted only after the day is live. So it
belongs with the lazy part: a file of its own in `pkg/std.cache/`, listed
in `index.json` and made by the same build step, fetched with the rest of
the library. Put inside the per-file entries, or in anything a day's
first load fetches, it would add bytes to the path this stage shortens.
Its size isn't known; SW-5784 should measure it before choosing between
shipping it and building it in the search worker. Either way it is easier
after 5b's stage 3, which already makes library-wide answers arrive
later than the day's.

## 8. Other findings

- **Navigation records are about 30% of the library's entries.** In this
  worktree's CLI cache, the 83 library files that have both kinds of
  entry total 10.2 MB without navigation and 14.7 MB with it (rough: the
  folder mixes builds). The server already has a mode that loads the
  library without navigation (`library_unnavigated`,
  `crates/elab/src/library.rs:1561`). If the day's first load took
  entries without navigation, it would be smaller again by up to a
  third; whether hovers and go-to-definition from the day into the
  library survive that I didn't check. An idea for after 5b, not part of
  it.
- **The design note's guess about on-demand loading is wrong for
  projects** (§5.4); `docs/proposals/playground-loading.md` §4.5 should
  say so when 5b is written up.
- **Single-file examples** (the playground's default page) use sessions
  that load the library on demand, so a list per example would save more
  than for a day. Not sized here.

## 9. Calls I made

- The closure is the day's four namespaces and what they import, as the
  CLI loads them. The page also fetches `Aoc.Common.Tests`' entry with
  the common file; I didn't count library files only that namespace
  needs, since no day's check loads it.
- "Compressed" is per-entry gzip, level 9, as the build would write it.
- I used the SW-5689 worktree's build, not the older one in the main
  checkout, and main's release binary for the closures, since this
  worktree has none; both read-only.
- A file per library file, with a list per day, over one "AoC pack": it
  saves a megabyte more per day and serves the other projects and the
  single-file examples. The grouping is easy to change after stage 2.
