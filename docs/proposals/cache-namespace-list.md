# A new namespace leaves other cache entries valid (SW-6317)

**Status:** design note, 8 December 2026, Opus paper lane. Found by SW-6310. D4019 accepted;
stage 1 built in SW-6330 (`crates/elab/src/state/project_names.rs`), with two differences
from §4: an entry keeps each question's own answer (so a miss names the question that
changed) rather than one hash over them all, and `names_of`/`syntax_error` record a fifth
question, `Names(k)` (what `import k (..)` brings), instead of nothing or `Whole`.
Stages 2 and 3 are not built. Since SW-6359, row 4 asks nothing of the list: each
extension keeps the namespace that declared it, so neither `x.f` nor writing an entry asks
`Owner(k)` of extensions the namespace can't see (asking it of every extension the session
held made day 7's `Tests` keep 3 questions from a `--jobs` worker and 110 from one session).
Marks: **[read]** read in the code (file:line, at `6e002cbc0`); **[measured]** measured
today with main's release binary on a probe project in the lane's scratch folder (§2.3), or
by a named source; **[estimated]** my reasoning.

It is the project-namespace twin of [narrow-cache-stamp.md](narrow-cache-stamp.md) (D3989:
record the library name lookups an entry made), and builds on
[interface-digest-cache.md](interface-digest-cache.md) (a namespace's key covers its
dependencies' digests) and [check-cache.md](check-cache.md) §"As built (stage 2)" (where the
namespace list entered the key). It doesn't repeat them.

## 1. In short

**The problem.** Every project namespace's cache key includes the sorted names of *all* the
project's namespaces **[read, `crates/driver/src/project.rs:913-918`]**. So adding a
namespace anywhere (a new AoC day, a scratch probe under `aoc/src/Aoc/Scratch`) re-checks
every namespace of the project, and removing it again re-checks everything a second time
(§2.3). For AoC that means `Aoc.Common.Proofs` alone, 67 s of elaboration and 14 s of
kernel at 4 jobs **[measured, SW-6310's `t2.txt`]**, whenever anyone adds a file; a check of
one day goes from about 2 s to about 100 s **[measured, the same files: 1.9 s cached,
98.5 s with Common.Proofs re-checked]**.

**Why the list is there.** A namespace's meaning can depend on namespaces it doesn't import:
a new namespace can take over a prefix that a name in an existing namespace used. That is
real, not theoretical: adding an empty namespace `P.Own.Parse.Deep`, which nothing imports
and which imports nothing, breaks `P.Own`'s `Parse.one` (§2.3). Without the list in the key,
`P.Own`'s entry would replay as fine while a fresh check fails.

**The change.** Take the list out of the key, keep `stitchwort.yaml` in it, and have each
entry record the **questions about the namespace list** its elaboration asked ("is
`P.Own.Parse` a project namespace or the start of one?", "which project namespace owns the
key `C.Grid.f`?"), with their answers. An entry is good when its key matches, as now, and
every recorded question gets the same answer from today's list. The answers are a pure
function of the list, which the driver has before anything is loaded, so checking them costs
microseconds and works for a plan that leaves a namespace unloaded and for `--jobs` workers.
Any read of the list the recorder can't describe records "depends on the whole list", which
is today's rule, so a gap costs speed, never correctness.

**What it should do.** Adding or removing a namespace re-checks the namespaces whose
recorded questions it changes, and the ones above those through their keys, and nothing
else. A new AoC day, a scratch file, a new `Tests` namespace: nothing re-checked but the new
namespace itself, so `check Aoc.Year2026.Day07` stays at about 2 s instead of about 100 s
**[estimated from the measured figures above]**. A new namespace that changes what existing
code means (the `P.Own.Parse.Deep` case) still re-checks that code; a test pins it.

## 2. What reads the namespace list today

### 2.1 Where the list lives [read]

The driver's analysis finds every namespace from the files' first lines, then hands the
elaborator four tables built from all of them (`analyse_units`,
`crates/driver/src/project.rs:1784-1810`):

| session field | what it is | set by |
|---|---|---|
| `project_namespaces` | the set of namespace names | `set_project_namespaces`, `crates/elab/src/project.rs:234-247` |
| `project_prefixes` | every name and every dot-prefix of one (`Aoc`, `Aoc.Common`, ...) | the same |
| `project_names` | per namespace, what `import N (..)` brings (from its syntax) | `set_project_names`, `:252` |
| `project_declared` | per namespace, the keys its files declare (from its syntax), for doc links | `set_project_declared`, `:272` |
| `project_syntax_errors` | per namespace, its first syntax error | `set_project_syntax_errors`, `:260` |

The key of namespace `N` is today (`namespace_cache_key`, `crates/elab/src/cache/mod.rs:1342-1418`;
`namespace_keys`, `crates/driver/src/project.rs:903-941`):

    K(N) = H(format, modes, N, S(N), [(D, G(D), project_names[D]) for D in closure(N)])
    S(N) = H("namespaces", sorted names of ALL namespaces, config, N, N's files' names and text)

So `project_names` is already keyed per dependency, `closure(N)` is recomputed from the
current list every run (the pre-pass, below), and the list itself is in `S(N)` whole.

### 2.2 Every reader, and what an entry would need [read]

Each row is a place elaboration reads the list. "Covered" says why a replay stays exactly
right without the list in the key; "record" is the question the entry must store otherwise.
The probe kinds are defined in §4.1.

| # | reader | what it decides | covered by / record |
|---|---|---|---|
| 1 | **The pre-pass** (`namespace_edges_with`, `crates/elab/src/project.rs:299-460`): qualifiers through `project_prefixes` (`PrePass::own_namespace`, `project_namespace`, `:587-599`), import items that are namespaces (`:350-370`, `:430`), `longest_namespace` of every qualified name (`:420`, `:450`) | which namespaces `N` depends on | **covered**: run fresh every time; its answer is `closure(N)`, which is in the key with each member's digest. A new namespace that becomes an edge of `N` changes `K(N)` |
| 2 | **Own nested namespace** (`CheckingLevels::own_namespace`, `crates/elab/src/scope.rs:360-366`): `Parse.one` in `P.Own` is "own" unless `P.Own.Parse` is a project prefix | whether a qualifier is the namespace's own nested namespace, or nothing | **record** `Prefix(P.Own.Parse)`. Not caught by the pre-pass or by clashes: the case of §2.3 |
| 3 | **Extension owner** (`extension_target`, `scope.rs:1818-1831`; `check_extension`, `:1837-1846`): `longest_namespace` of a type's key | whether `def T.f` adds to another namespace's type | **record** `Owner(key)` |
| 4 | **Extension visibility** (`visible_extension`, `scope.rs:1886-1917`): the extender of each `T.f` is `longest_namespace(k)` | which extension `x.f` means | **record** `Owner(k)` for each `k` considered |
| 5 | **Wildcard imports** (`add_wildcard`, `scope.rs:3307`; `wildcard_source`, `:3364-3402`): `project_namespaces.contains(k)`, then `project_names[k]` | what `import K (..)` brings, and whether `K` extends | **record** `Namespace(k)`. The names themselves are in the key when `K` is a dependency (row 1); the membership answer is recorded anyway, since the import is resolved by the checker, not the pre-pass |
| 6 | **Qualifier at project level** (`CheckingLevels::project_namespace`, `scope.rs:368-372`) | whether `A.x` is a project qualifier | **not the list**: it reads the loaded scope (`scope.is_namespace`). See finding F2 |
| 7 | **Doc links** (`doc_links.rs:146-158`, `:189-198`, `:206-245`): `project_namespaces`, `project_prefixes`, and every namespace's `project_declared` | whether a link resolves, and the nearest name | **covered**: never cached; dropped from the entry and worked out again on every replay (`cache/mod.rs:1200`, `:1498-1509`) and in a plan (`doc_links_quiet`, `crates/driver/src/project.rs:569-573`) |
| 8 | **Errors only**: `E-FOREIGN-NAMESPACE`'s owner scan (`scope.rs:1700-1758`), the unknown-name note "`x` is the namespace `Q`" (`:2686-2720`), `E-IMPORT-WILDCARD` refusals (`:3392-3402`, `:3466-3480`), `E-USES-FAILED` (`:3502-3535`), `hidden_extenders` (`:1919`) | the text of an error | **covered**: an entry is only written for a namespace with no error (D284). An error built and thrown away would still read; the recorder records `Whole` there until shown to be error-only (§4.2) |
| 9 | **The key itself** (`cache/mod.rs:1395`): `project_names[D]` for each dependency | | **covered**: in the key |
| 10 | **Analysis diagnostics**: `E-NAMESPACE-CLASH` (`clashes`, `crates/driver/src/project.rs:1864-1896`), duplicate and misplaced namespaces | whether the project is checked at all | **covered**: worked out every run, and an analysis error stops the check before any namespace is checked or replayed **[measured, §2.3]** |
| 11 | **Replay re-applies imports** (`cache/mod.rs:1506-1507`) | the links' and hovers' imports | reads rows 4-5 again with today's list and **drops their errors**. Safe only because the entry's recorded questions (row 5) guarantee the same outcome; the implementer must not record these replay-time reads into the entry being replayed |
| 12 | **`auto`'s candidates** (`visible`, `crates/elab/src/auto.rs:1605-1631`) | which definitions `auto` may use | **not the list**: the closure and `namespace_defs` |

Not readers: tests' names, instance search (by type and interface, over what is loaded,
which for a project is the closure), the test-result cache (keyed by test content; a new
namespace leaves `test` results cached **[measured, §2.3]**).

The design doesn't rest on this list being complete: §4.2's accessor makes an unlisted read
record `Whole`.

### 2.3 Measurements [measured]

Main's release binary, `STITCHWORT_JOBS=2`, a probe project with `P.Types` (a record
`Grid`), `P.Ext` (`def Grid.area`), `P.Use` (imports both, calls `g.area`) and `P.Own`
(`def Parse.one`, `def two := Parse.one + 1`):

| step | result |
|---|---|
| cold, then warm | 4 written; then 4 cached, 26 ms |
| add `P.Other` (one `def`, imported by nothing) | **all 4 old namespaces re-checked**, 5 written |
| warm | 5 cached |
| remove `P.Other` again | **all 4 re-checked** (writing an entry deletes the unit's older ones, so the 4-namespace entries were gone) |
| add `P.Own.Parse.Deep`, `check --no-cache` | `E-UNKNOWN-NAME` in `P.Own`: "unknown name `Parse.one`" (row 2). `P.Own`'s closure doesn't include the new namespace, and no clash is reported |
| add `P.Own.Parse` instead | `E-NAMESPACE-CLASH` (`P.Own.Parse` vs `Parse.one`), and nothing else is checked, even with an error added to another namespace (row 10) |
| add `P.Ext.Grid` | `E-NAMESPACE-CLASH`, likewise |
| add `P.Ext.Grid.Deep` | checks clean: the extension's owner is still `P.Ext` |
| `test`, then add `P.Other`, `test` | both tests "cached" after the addition |

So the list matters to exactly the reads in rows 2-5, and a clash covers the commonest way
they could change (a new namespace equal to a declared name's prefix), but not all of them.

## 3. Options

| option | a new AoC day re-checks | the `P.Own.Parse.Deep` case | complexity | how it fails |
|---|---|---|---|---|
| **A. Leave it** | every namespace | caught (everything misses) | none | can't |
| **B. Closure only:** drop the list, keep the closure | nothing | **stale hit**: `P.Own` replays as passing; a fresh check fails | a line | unsound by §2.3. Rejected |
| **C. Nested names only:** the key holds the names of the namespaces nested under `N` or under any namespace in its closure | nothing | caught (`P.Own.Parse.Deep` is under `P.Own`) | small: a filter in `namespace_keys`, no recorder | sound only by an argument over every reader (rows 2-5 all ask about names under a closure member, or under `N`), with nothing to catch a future reader that asks something else. Imprecise where it matters most: a new `Aoc.Common.Foo` is under `Aoc.Common`, which is in nearly every AoC namespace's closure, so it re-checks all of AoC |
| **D. Names in scope:** the key holds a digest of the names `N` can see | n/a | | as E: "can see" is only known by recording | rejected: the recorder is the cost, and E uses it more precisely |
| **E. Recorded questions (recommended):** the entry lists the list-questions it asked, with a hash of their answers | nothing | caught: `P.Own` recorded `Prefix(P.Own.Parse)`, whose answer flips | a recorder at four readers, an accessor, a header field, one validation | a read that bypasses the recorder is a stale hit: closed off by making the fields private behind the accessor (§4.2) |

E is the brief's proposal and D3989's mechanism applied to the project's names. It is
simpler than D3989's: the answers come from a set of a few hundred strings the driver
already has, not from the library index, so nothing needs loading or indexing to validate.

## 4. The design: recorded questions

### 4.1 Probes and answers

A **probe** is a question put to the namespace list; its **answer** is computed from the
current analysis's list only.

| probe | answer | asked by |
|---|---|---|
| `Namespace(k)` | whether `k` is a project namespace | rows 5, and `longest_namespace(k, equal = true)` |
| `Prefix(p)` | whether `p` is a project namespace or the start of one | row 2 |
| `Owner(key)` | the longest project namespace `Q` with `key` starting `Q.`, or none (`longest_namespace(key, false)`, `crates/elab/src/project.rs:465-476`) | rows 3, 4 |
| `Whole` | the sorted list (today's rule) | any other read |

An entry's sealed header gains the sorted probe list and one hash over the answers, beside
D3989's library probes if that is built (the two lists are independent; a project probe is
never a library probe). The key loses the list: `namespace_keys` keeps `config` and the
namespace's own files in `S(N)` and drops the `"namespaces"` part.

### 4.2 Recording, and failing closed

- **One accessor.** The five fields move into a `ProjectNames` struct whose fields are
  private to one module; its methods (`is_namespace`, `is_prefix`, `owner`, `names_of`,
  `declared`, `syntax_error`, and `iter` for scans) are the only way in. `is_namespace`,
  `is_prefix` and `owner` record their probe; `iter` records `Whole`; `names_of`, `declared`
  and `syntax_error` record nothing because their uses are covered (rows 5, 7, 8; `names_of`
  is asked only for a dependency, whose names are in the key, and records `Whole` when asked
  about any other namespace).
- **Recorder per namespace.** Started where `elaborate_namespace` begins a namespace, ended
  when its entry is written. A library file loaded in the middle records nothing (library
  files never read the project list). The pre-pass is outside any namespace and records
  nothing: its answers are the closure (row 1).
- **Error paths.** The scans in row 8 go through `iter` and so record `Whole`. That is
  correct and costs nothing when the error is reported (no entry is written). If one of them
  turns out to run speculatively in a namespace that succeeds, the debug line below shows
  it, and it is made lazy; a precision fix, not a soundness one.
- **Replay doesn't record** into the entry it is replaying (row 11).
- **No way round.** A source-level test fails if the fields are named outside the accessor
  module (the pattern narrow-cache-stamp §5.2 proposes for the library table).
- **Debugging.** `STITCHWORT_CACHE_DEBUG` (which already lists the key's inputs) prints the
  first probe whose answer changed on a miss.

### 4.3 Validating

An entry is an exact hit when its key matches (as now, minus the list) and the hash of its
probes' answers, recomputed against today's list, matches the stored one. Validation runs
in three places, all before anything loads: the replay (`replay_namespace`,
`cache/mod.rs:1901`), the plan that leaves a namespace unloaded (`plan_entry`, `:1188`), and
`--jobs` workers (which replay through the same code). The list is in every process (each
runs the analysis).

### 4.4 Why a replay can't be stale

> **Claim.** If `N`'s key matches and every recorded probe has its recorded answer,
> elaborating `N` now produces the stored entry.

Elaboration of `N` is a function of its text, modes and configuration (in the key), what it
reads from its closure (in the key through each dependency's digest or text key, and
`project_names`), the library (its own checks: the library list and stamp, or D3989's
probes), and its reads of the namespace list. Run the stored elaboration and a fresh one
side by side: they agree up to their first read of the list; that read is recorded, so it
has the recorded answer, which is today's; so they continue the same way. By induction every
read is a recorded one with an unchanged answer, and the results are equal. It rests on:

- **B1. Every read is recorded.** The private fields and the source-level test (§4.2).
- **B2. The closure is the closure.** `N`'s elaboration sees, of other namespaces, only its
  closure. This is the assumption today's cache already makes (an edit to a namespace
  outside the closure doesn't change `K(N)`) and `auto` enforces it for candidates
  (`auto.rs:1605-1631`). F2 below is the one place I found where checking reads the session's
  loaded scope instead; in the cases I traced it only decides between two errors.
- **B3. What is worked out fresh stays fresh.** Doc links and analysis diagnostics are never
  taken from an entry (rows 7, 10).

**When could a new namespace change a result without a recorded probe noticing?** Only by
breaking one of those: a read of the list that isn't through the accessor (B1), a dependence
on a namespace outside the closure through the loaded scope (B2), or a cached diagnostic
that reads other namespaces (B3; doc links were exactly this, and SW-1045 took them out of
entries). What stays as conservative as today: a changed `stitchwort.yaml`; any `Whole`.

Removing a namespace needs nothing extra: if `N` depended on it, the closure changes (row 1);
if `N` only asked about it, the probe's answer changes.

## 5. Costs

- **Entry size.** One probe per distinct qualifier and extension lookup. `Aoc.Common.Proofs`
  (24 files, 8,830 lines) writes 278 distinct words before a `.` **[measured, grep]**, an
  upper bound since most are field accesses or library qualifiers; at about 30 bytes each,
  under 10 KB, against its entry's 15 to 22 MB **[measured, `aoc/.stitchwort/cache`]**.
  Negligible.
- **Replay and planning.** Hundreds of lookups in a set of 345 names (AoC has 345
  namespaces **[measured]**): microseconds **[estimated]**.
- **Elaboration.** A set insert at each recorded read; far below measurement noise
  **[estimated]**; to be logged in the performance log in the build.
- **Format.** One `FORMAT` bump: every entry is rewritten once.

## 6. Tests

In `crates/driver/tests/projects/check_cache.rs`, beside the test this changes:

1. `a_new_namespace_or_configuration_is_a_miss` splits: a changed `stitchwort.yaml` is still
   a miss for all; **a new unrelated namespace is a hit for all the others** (and its own
   write); removing it again is a hit.
2. **The §2.3 case:** fill with `P.Own`; add `P.Own.Parse.Deep`; the warm check must report
   `P.Own`'s `E-UNKNOWN-NAME`, as `--no-cache` does.
3. **Extension owner:** a namespace using an extension `C.T.f` through `import C (..)`; add a
   namespace that changes `Owner(C.T.f)` without a clash, if one exists (the test documents
   that a clash covers it otherwise).
4. **Wildcard target:** `import K (..)` where `K` becomes or stops being a namespace.
5. **Plans and workers:** test 2 with `--jobs 2` and with a plain `check` that leaves `P.Own`
   unloaded.
6. **Fail closed:** a test-only read through `iter` records `Whole`, and the entry misses on
   any change to the list; the source-level test of §4.2.
7. **Differential:** for each fixture above, warm equals `--no-cache` in diagnostics and
   hashes (the existing `fresh_and_cached` helper does this).

For Overmind's fuzzers, a later step: add a random namespace whose name is drawn from the
corpus's qualifiers and declared prefixes, and compare a warm check of AoC with
`--no-cache`. Any difference is a stale hit with its reproducer.

## 7. Stages

| # | what | model | estimate (agent time) |
|---|---|---|---|
| 1 | The accessor and recorder, the probe list and answer hash in the sealed header (`FORMAT` bump), validation in replay and plans, the list out of `namespace_keys`, the debug line; tests 1-7 | Opus (the cache's trust boundary); an Opus review of the reader list against §2.2 | 60-90 min |
| 2 | If a `Whole` shows up in AoC entries (a speculative error scan, row 8), make that scan lazy. Checked by counting `Whole` probes over AoC entries, which is a whole-project run, so the verifier's or Overmind's | Sonnet | 20 min, only if needed |
| 3 | The namespace mutation in the cache fuzzer | Sonnet | 30 min |

For comparison, SW-6310 (the cache's foreign-file rule, a smaller change in the same code)
took 28 min against a 60 min estimate. Stage 1 is independent of D3989; if both are built,
the second to land shares the first's header layout, so they shouldn't run at the same time.

## 8. Calls I made

- Recorded questions over option C: the same soundness shape as D3989, fail-closed, and
  precise where C is worst (a new namespace under `Aoc.Common`).
- Answers from the analysis's list, not from the loaded scope, so validation needs nothing
  loaded.
- The configuration stays in the key whole: it was out of scope, and changes rarely.
- No shadow mode, unlike D3989: the answers are a pure function of a list the session
  already holds, the readers are four call sites, and the differential tests compare warm
  with fresh directly. If Matt prefers one, it is cheap: validate and count the would-be hits
  while still keying on the list, for a few days.
- The replay-time import pass (row 11) keeps its current shape; only noted for the
  implementer.

## 9. Findings

- **F1.** Removing a namespace re-checks everything a second time, because writing an
  entry deletes the unit's older entries (§2.3). This note fixes it as a side effect.
- **F2.** Checking decides "is `A` a project qualifier" from the loaded scope
  (`CheckingLevels::project_namespace`, `scope.rs:368-372`), while the pre-pass decides it
  from `project_prefixes` (`project.rs:597-599`). In a whole-project check the scope can hold
  namespaces outside `N`'s closure, checked earlier in the run. I traced only cases where
  both answers lead to an error, so no wrong result is known; worth a ticket to make both
  read the list (it would then be one more recorded probe).
- **F3.** The `P.Own.Parse.Deep` case is also a confusing message: adding a namespace
  elsewhere makes `Parse.one` "unknown", and the note suggests `import Std (Parse)`. The
  error could say that `P.Own.Parse` is now the start of namespace `P.Own.Parse.Deep`, so
  `Parse.` no longer means `P.Own`'s own names (and a clash check could catch it up front,
  as it does for `P.Own.Parse` itself). Worth a ticket; user-visible, so the fix's wording
  is a small call, not this note's.
- Not covered: the configuration's share of the key; how often AoC's real additions change a
  probe (stage 1's tests and the debug line will show it; I expect almost never, since AoC
  namespaces nest by year and day).

## 10. Decision for Matt

**D4019: Should a project namespace's cache entry stay valid when another namespace is
added or removed, as long as the questions it asked about the list of namespaces still have
the same answers?**
*The problem:* adding any file with a new namespace (a new AoC day, a scratch probe) throws
away every cached namespace in the project, and removing it does so again. For AoC that
re-checks `Aoc.Common.Proofs` (about 80 s) and everything else; a check of one day goes from
about 2 s to about 100 s (measured, §1). *The change:* the list of all namespace names
leaves the key; instead each entry records the few questions it asked about that list
(such as "is `P.Own.Parse` the start of a namespace?") and is reused when they all have the
same answers today; any read that can't be described that way counts as "depends on the
whole list", as now. *What it should do:* a new day or scratch file re-checks only itself:
about 2 s instead of about 100 s for a one-day check (estimated). A new namespace that does
change what existing code means still re-checks that code; tests pin the case found here,
where an empty new namespace `P.Own.Parse.Deep` breaks `P.Own`. *Why it is yours:* it
replaces a blunt, obviously safe rule at the cache's trust boundary with a precise one whose
safety rests on every read of the list going through the recorder. **[rec: yes, built
directly without a shadow mode (§8); one Opus lane, 60-90 min.]**
