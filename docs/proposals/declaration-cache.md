# An edit re-checks only what it can affect: reuse within a namespace (SW-6323)

**Status:** design note, 8 December 2026, Fable paper lane, for Matt's decisions (D4020 to
D4022, at the [end](#11-decisions-for-matt)). Asked for by Matt through the AoC session.
Nothing is built. Marks: **[read]** read in the code (file:line, at `cd5d357f4`);
**[measured]** measured today with main's release binary (built from `cd5d357f4`) on probe
projects in the lane's scratch folder, `STITCHWORT_JOBS=2`, load average about 5 (§2), or by
a named source; **[estimated]** my reasoning; **[not verified]** where I stopped.

It reopens D278 of [check-cache.md](check-cache.md) (§4.1: the unit is a namespace, never a
declaration) and builds on four things built since that choice:
[interface-digest-cache.md](interface-digest-cache.md) (interface hashes),
[parallel-checking.md](parallel-checking.md) §8.2 and
[parallel-checking-stage-3.md](parallel-checking-stage-3.md) (sealed theorems; the interface
pass, which already checks a namespace with its proofs left out),
[incremental-recheck.md](incremental-recheck.md) §3.4 (the same goal in memory, for the
editor; its stages 4a and 4b are not built) and
[cache-namespace-list.md](cache-namespace-list.md) (D4019: recorded questions that fail
closed). It doesn't repeat them.

## 1. In short

**The problem.** The check cache's unit is a namespace. Any edit to a file re-checks every
declaration of its namespace. Appending one trivial theorem to
`aoc/src/Aoc/Year2026/Day07/Proofs/Correct.sw` takes 15.1 s, of which the new theorem is
5 ms and one unchanged theorem, `Instruction.equationHolds`, is 13.0 s **[measured, §2]**.
And while the file has an error anywhere (the usual state of a proof being written) nothing
is saved at all, so the next edit pays the 15 s again **[measured, §2]**.

**The finding that shapes the design.** In proof namespaces nearly all the time is in
theorems' proofs: 99.98% in `Aoc.Year2026.Day07.Proofs`, 99.2% in `Aoc.Common.Proofs`
**[measured]**. And a proof is the one thing nothing else can see: since D3722 no later
declaration can look inside a theorem's proof, and the interface pass already relies on
that. So proofs can be reused one at a time with every definition and every statement still
checked fresh on each run, which removes the two things that made per-declaration reuse
"large and fragile" in check-cache.md §4.1: nothing has to be replayed that later
declarations read, and a reused proof can be validated against the fresh statement instead
of trusted on the strength of a recorded dependency list.

**The change (recommended).** *Proof records.* When a theorem's proof checks, the cache
keeps a record of it: the proof term and what belongs to it. On a later run the namespace is
checked as now, declaration by declaration, but at each theorem, after its statement has
been checked fresh, a matching record is used instead of elaborating the proof. A record
matches when the proof's text, the freshly checked statement and everything checked before
the theorem (by interface: statements and definitions, not other proofs) are the same; and
before it is used, every declaration its proof term mentions must be present with the same
interface hash. Records are written theorem by theorem, also when another declaration of the
file has an error.

**What it should do.** After an edit, a proof is checked again only when its own text
changed, or a definition or statement above it did. Editing a proof never re-checks another
proof.

| edit to `Day07/Proofs/Correct.sw` | today | with proof records |
|---|---|---|
| append a theorem | 15.1 s **[measured]** | about 0.6 to 0.8 s **[estimated, §6]** |
| the same while another theorem has an error | 15.9 s, every time **[measured]** | the same 0.6 to 0.8 s |
| edit any proof but `equationHolds`'s | about 15 s | under 1 s, plus that proof |
| edit a statement or definition below `equationHolds` (20 of the 28 declarations) | about 15 s | 1 to 3 s: the proofs after the edit, never `equationHolds` |
| edit a statement or definition above it (7 declarations) | about 15 s | about 15 s (stage 2, §8, removes this where the edit is unrelated) |
| no edit | 0.12 s **[measured]** | 0.12 s |

Code namespaces gain nothing (`Aoc.Common`: 2% of its time is proofs), and they don't need
to: they take about a second.

## 2. Measurements [measured]

A copy of `Aoc.Common`, `Aoc.Common.Proofs`, `Aoc.Year2026.Day07` and
`Aoc.Year2026.Day07.Proofs` in a scratch project, `check Aoc.Year2026.Day07.Proofs`,
`STITCHWORT_TIMINGS=decls`.

| run | wall | of which |
|---|---|---|
| cold, 2 jobs | 30.1 s | `Day07.Proofs` 15.08 s elaboration + 0.51 s kernel; `Aoc.Common.Proofs` 17.9 s + 1.1 s |
| warm, no edit (3 runs) | 0.12 to 0.14 s | the namespaces are left unloaded |
| warm, everything loaded (`STITCHWORT_SKIP_UNNEEDED=0`) | 0.51 s | replaying `Day07.Proofs`: 29.5 + 11.5 = 41 ms; `Aoc.Common.Proofs`: 64 + 36 = 100 ms |
| append `theorem probeAppended: 1 + 1 = 2 := Refl` (an error: `Refl` isn't a name) | 15.9 s | `Day07.Proofs` 15.4 s; nothing written |
| fix it (`byComputing`) | 15.1 s | `Day07.Proofs` 14.6 s; `probeAppended` 5.1 ms |
| no edit again | 0.12 s | |

Inside `Aoc.Year2026.Day07.Proofs` (28 source declarations, 72 kernel declarations with
their helpers, 578,591 term nodes, an entry of 2.08 MB):

| | time | share |
|---|---|---|
| `Instruction.equationHolds` (line 68 of 628; 456,041 nodes) | 13,034 ms (285 ms of it kernel) | 84% |
| `locateAmbiguous` | 1,777 ms | 12% |
| the other 22 theorems | 626 ms | 4% |
| the 3 `def`s and the `type` | 2.5 ms | 0.02% |

Other shares, from the same run:

- `Aoc.Common.Proofs` (24 files, 545 theorems): theorems 18,964 ms, everything else 147 ms
  (0.8%). Its interface pass, which checks its definitions and all 545 statements and no
  proof, took 664 + 43 = 707 ms against 18,988 ms for the full check: 3.7%, about 1.3 ms a
  theorem.
- `Aoc.Common` (code): theorems 31.5 ms of 1,450 ms (2%).
- `tools/fmt`: 78% of the work is proofs **[measured 24 Nov, parallel-checking-stage-3.md
  §1]**; the interface pilot left out 2,364 of 2,869 proofs in `aoc` and 4,527 of 5,578 in
  `tools/fmt` **[measured there, before rules 3 and 5 were dropped; all are deferred now]**.

Replay costs about 20 ms a megabyte of entry, or 0.07 to 0.6 ms a kernel declaration; the
kernel checking `Day07.Proofs`'s terms again would cost 512 ms (3.3% of its cold check).

A second probe, for §3: a two-namespace project where `P.A` has `import P.Lib (..)`,
`def twice (n: Nat): Nat := helper n` and `theorem twiceTwo: twice 2 = 4 := byComputing`,
with `helper n = n + n` in `P.Lib`. Appending `def helper (n: Nat): Nat := 0` to the end of
`P.A`'s file gives `E-REFL` at `twiceTwo` ("computing the left side gives `0`"), with no
other message: **a declaration added at the end of a file changed what an earlier, unchanged
definition means**, and made an unchanged theorem false.

## 3. What a declaration's check can depend on

A namespace is checked in three steps (`crates/elab/src/module.rs:5-40`, `:401-724`
**[read]**): every top-level name is entered first; a syntactic pass works out which
declarations each one names (`dependencies`, with *speculative* edges for dot calls); then
the strongly connected components are checked in dependency order, the earliest in the
source first among those that are ready. Every definition and test is ordered after every
instance of the namespace that doesn't depend on it (`instance_edges`, `:2535-2544`), and
uses of a test after its `@[reading]` theorem.

Within its namespace, the check of a component `c` can read:

| # | what | precisely | what follows |
|---|---|---|---|
| 1 | **Earlier definitions and data types** | their types *and bodies* (conversion and evaluation unfold them), the facts stored on them, their generated helpers, equations and table rows (`state/tables.rs`: 33 tables, among them records, interfaces, instances, readings, rule sets, walk tags, defaults) | a definition is known to later declarations in full; replaying one means replaying everything it wrote |
| 2 | **Earlier theorems** | the statement only. Evaluation, conversion and hashing never read a sealed proof (Lemma B′, parallel-checking.md §8.2); the interface pass checks whole projects that way, with matching digests in 291 of 291 `aoc` namespaces **[measured there]** | a proof can be left out, or swapped for another proof of the same statement, and nothing later can tell |
| 3 | **Instances** | found by type, not by name: any instance of the namespace checked before `c` may be chosen, and a new one may make a search ambiguous | adding or changing an instance can affect every later declaration; the check order already puts instances first |
| 4 | **The namespace's name table** | all top-level names are visible everywhere. A new name can change what an existing reference means without the referring text changing (§2's probe); a dot call `x.f` considers every `T.f` | "its text and what it used are unchanged" does not make a declaration unchanged. The dependency pass sees these (the new name becomes an edge), and it runs fresh, before anything is checked |
| 5 | **Scans over what is checked so far** | `auto` uses a definition of the module only if it is final, in the same file and *written above* (`auto_eligible`, `module.rs:3621-3637`: by source position, not check order); other readers go over tables or every definition (a scan in `reading.rs`, as parallel-checking.md §8.2 found; congruence candidates per namespace, `module.rs:408`; walk and rule-set tables) **[the list is not complete, and the design doesn't need it to be: §5.3]** | the result depends on the set of declarations checked before `c`, and on source positions, not only on what `c` names |
| 6 | **Whether what it uses succeeded** | a failed or unfinished declaration is a stand-in; its users are never finished (`module.rs:584-600`, `E-USES-FAILED`) | a record is only good for a proof that fully checked, and a stand-in's hash differs, so a reference to one never validates (§5.3) |
| 7 | **Lints and whole-namespace passes** | some warnings ask about names nothing refers to (`W-CTOR-HIDES` reads `module.referenced`; `W-LAMBDA-SHADOW` asks whether a binder's name is a function of the module); unused imports and doc links run over the whole namespace at the end (`module.rs:783-792`) | the end passes run fresh every time, as now; a per-declaration warning that reads the name table is a recorded question (§5.2, K5) |
| 8 | **Positions** | terms carry spans (`Loc`), as do warnings, lifted helpers and navigation records; content hashes ignore them | a reused declaration's spans move with the text: stored relative to the declaration's start |
| 9 | **Session history** | nothing by design: metavariables are emptied after each component (I5), each component has its own budget (`module.rs:525-526`), generated names are numbered within their owner (I4). Known exception: step counts vary slightly with what was checked before (SW-4652, memo tables), so a proof within a fraction of a percent of its step limit can pass in one history and fail in another. That is true between a cold and a warm check today | none new |
| 10 | **`--jobs` workers** | a worker's proof job is the ordinary whole check of the namespace in the worker's session; its interface pass skips proofs | records are files keyed by content, so workers read and write them like entries; the interface pass doesn't touch them |

Rows 4 and 5 are why check-cache.md §4.1 called per-declaration reuse fragile, and they are
real. Row 2 is what has changed since: it gives a kind of declaration that can be reused
without anything depending on the reuse being faithful.

## 4. Options and their end states

| | option | append a theorem | edit a proof in the middle | edit a statement or definition in the middle | what it needs | how it fails |
|---|---|---|---|---|---|---|
| A | **Leave it** (namespace unit) | everything | everything | everything | nothing | can't |
| B | **Prefix reuse on disk**: replay the old entry's components up to the first changed one in check order, check the rest | only the new theorem, if nothing sorts after it | everything after it in check order, the slow ones included | the same | per-component replay of *all* kinds: tables, helpers, instances, tests; a comparison of the two runs' component lists and dependency edges | a definition replayed although its meaning changed (§2's probe, if the comparison misses an edge): every later theorem is then proved about the old definition. Silent, and it changes what statements mean |
| C | **Per-declaration entries for every kind**, keyed by own text, the interfaces of what it uses, and recorded lookups (the D4019 idea) | only it | only it | it and what really depends on it | B's replay, plus a recorder at every reader of rows 3 to 5 and 7: dozens of sites, against four for D4019 | as B, for definitions. For proofs, as E |
| D | **In memory only** (incremental-recheck.md §3.4: marks per component, a captured tail) | only it | it, plus a replay of the tail | everything after | a live session: the editor and the playground. Nothing for `stitchwort check`, lanes, or the AoC session, which run a process per check | kernel re-checks the tail in that design, so only a wrong message |
| E | **Proof records** (recommended): C restricted to theorems' proofs; definitions and statements always checked fresh | only it | only it | the proofs after it in check order (stage 1); only those that read it (stage 2) | a record per proof; a running interface digest; the trusted admission the cache already has | §5.3: a reused proof is always a kernel-checked proof of the fresh statement; a wrong key can only hide an error or warning *inside that proof* |

**B against E.** B is Lean's rule, and it doesn't fit this checker as well as it fits Lean:
the order is dependency order, so "the first changed declaration" is a position in a
computed order, and an edit to a proof near the top re-checks nearly everything, which E
never does. B also has to replay definitions, which is where the stale-meaning risk lives.

**C against E.** C's extra over E is reusing definitions, statements and data types. They
are 0.02% to 4% of a proof namespace's time, and the whole of a code namespace's, which is
about a second. That gain doesn't pay for C's recorder or its risk. E's stage 2 takes C's
precision for proofs only, where a mistake is harmless (§5.3).

**D against E.** They are not rivals in principle, but E gives the editor and the playground
the same result through the cache they already use (`GatedCache`, the playground's
`LayeredStore`), with no second mechanism: incremental-recheck.md's stage 4b (capture the
tail, replay it with moved spans) becomes unnecessary, and its stage 4a (keep the session's
prefix) becomes a later saving of the fresh part, about 1.3 ms a theorem. D alone leaves the
command line as it is, which is where the AoC session and the lanes are.

## 5. The design: proof records

### 5.1 Which proofs

Exactly the theorems whose proofs the interface pass leaves out
(`crates/elab/src/cache/deferral.rs` **[read]**): a component holding only theorems, none an
instance, synonym or export, none `opaque`, with no `unfolding` list, parameter default or
attribute other than `@[reading]` and `@[walk…]`, and no syntax error. It is decided from the
source alone. Recursive, mutual and `decreasing` theorems are included (one record for the
component). Everything else is checked as today. Using the same rule means Lemma B′ is
relied on exactly where `check --jobs` already relies on it.

*Since SW-9047 (December 2026)* the rule speaks of the source only. In an abstract type's
home a theorem with no `unfolding` clause unfolds the home's sealed definitions before it
(abstract-types.md §6a rule 1), and the helpers of its proof are opaque and unfold them too.
Outside the home, a closed computation is proved by such a helper. These theorems have
records as well: a record holds each definition's opaque mark and list. A theorem with a
clause of its own still has none, but a definition record (cache-end-state.md, stage 5).

### 5.2 The flow, the record and the key

In the component loop of `elaborate_namespace_untimed` (`module.rs:513`), for such a
component:

1. Check the statements as now (the kernel's `declare_def`).
2. Work out the key and look for a record. The key is a hash of:
   - **K1** what a namespace's key covers apart from its own text: the build, modes and
     limits, and each dependency's interface digest (and D3989's and D4019's recorded
     questions when those are built);
   - **K2** the namespace's name, the theorems' paths, which file they are in, and the
     component's source text, positions left out;
   - **K3** the hashes of the statements just checked;
   - **K4** the *prefix digest*: a running hash, in check order, of the interface of every
     component of this namespace admitted so far. It is the namespace's interface digest
     (sealed proofs and what only they reach left out, interface-digest-cache.md §1.3 and
     stage C) taken component by component, so a proof contributes nothing to it, whether it
     was elaborated or reused. Each member is hashed with its file and whether it is written
     above the theorem (row 5: `auto` reads that);
   - **K5** the answers to the questions the proof's elaboration asked of the namespace's
     name table outside the dependency pass (row 7), recorded as D4019 records its probes,
     with "the whole name table" for a read the recorder can't describe. The record holds
     the questions; its key is checked with today's answers. The dependency pass's own
     edges for the component are part of K2's meaning and are hashed with it.
3. **A record is found.** Validate it (§5.3, V1 to V4) before anything changes. Then admit
   the proof through the cache's trusted admission (`Elaborator::admit_replayed`, the one
   place a replay reaches the kernel), put back what belongs to it, and go on. Anything
   that doesn't fit is a miss.
4. **No record.** Elaborate the proof as now. If the component is `Checked` (no error, no
   open goal, not relying on one), write its record.

A record holds what the proof added and nothing a later declaration reads: the proof term
and its group; the helpers private to it (`t.%matchN`, a local `def` or `theorem`, D3736)
with their rows; its warnings and hints; its navigation records when navigation is on; the
library equations it had made on demand; every outside declaration its terms mention, by
path and interface hash; and K5's questions. Spans are relative to the component's first
token. It is sealed like an entry: checksum, the directory's salt, the build.

At the end the namespace's entry is written as now if the namespace is clean, with its
usual key and digest. Nothing about entries, planning, `--jobs` or the digest changes.

Where records live, one file a theorem or one pack a namespace, and how many old ones are
kept (the playground keeps two per unit so an undo hits) are implementation choices.

### 5.3 Why a reused proof is right

Two claims, of different strength.

> **Claim S (what is accepted).** If a record is admitted for theorem `t`, the kernel would
> accept its proof term for `t` in this session.

It rests on what is validated at the hit, not on the key:

- **V1** the record's statement hashes equal those of the statements this run just checked;
- **V2** every declaration the record's terms mention is present, final, not a stand-in, and
  has the recorded interface hash (for a definition or data type that is its content hash,
  bodies and all; for a theorem, its statement);
- **V3** the record was written by this build with these modes and limits;
- **V4** its checksum and salt.

The kernel's verdict on a term depends only on the term and the declarations reachable from
it (Lemma W, parallel-checking.md §2.3, which the namespace cache and `check --jobs` already
rest on), and by Lemma B′ on theorems' statements alone. V1 and V2 say those are what they
were when the kernel accepted this term. (*Since SW-9047* the verdict depends on what the
theorem may unfold too, which is the closure of its list. So V1's statement hash covers the
list, in order, and all that it brings, each by path and interface hash. The interface hashes
alone don't say it: since SW-6177 a definition's hash leaves out what it can't itself reach
of what it unfolds, SW-9114.) So the theorem really is proved, whatever the
elaborator would do with the proof's text today. This is a narrower trust than a namespace
hit's: that one believes "same text and same dependency digests give the same result", which
needs the key to be complete; this one believes only "the kernel accepted exactly this term
against exactly these interfaces".

And because definitions and statements are never taken from a record, **what every
statement says is always what a fresh check says it says.** §2's probe can't go wrong here:
`twice` is elaborated fresh, its hash changes, and V1 and K4 both refuse `twiceTwo`'s record.

> **Claim F (same answer as a fresh check).** If the key matches, elaborating the proof now
> would give the record: the same term, warnings and navigation.

This one does rest on the key: the proof's elaboration must read nothing but its text (K2),
its statement (K3), the declarations admitted before it through their interfaces (K4; rows
1 to 3, 5, 6 and position facts), other namespaces and the library (K1), and the name table
(K2's edges, K5). K4 is deliberately blunt, the *whole* prefix, so that no reader of rows 3
and 5 needs finding: it is D4019's "depends on the whole list" used for everything.

**If Claim F fails** (a reader of something outside the key): the run reuses a proof that
fresh elaboration would now reject or warn about, for example because a search became
ambiguous. The outcome is a missing error or warning inside that one proof, in a theorem
that is nonetheless proved (Claim S). It cannot spread: nothing reads a proof, and the
namespace's digest leaves proofs out. `check --no-cache` and every gate still report it,
since none of them reads the cache (D286).

**If Claim S's validation has a bug** (the reference walk misses a mention): a proof term is
admitted on trust that the kernel would refuse. That is the cache's existing trust boundary
(D1660), reached more often. Hence the review in §9 and the kernel mode in §7.

### 5.4 What a record is not written for

A component that failed, is unfinished, or relies on an open goal; a theorem outside the
deferral rule; anything while loading the prelude or a library file (library files keep
their own entries); a namespace that exports to JavaScript or has validators (never cached
today). Under `--no-cache` records are neither read nor written.

## 6. Costs

- **A run after an edit** [estimated from §2]: the fixed warm cost with everything loaded
  (0.51 s here; most of it loading the library and `Aoc.Common.Proofs`), plus the fresh
  part of the edited namespace (definitions and statements: about 1.3 ms a theorem, so
  30 to 60 ms for `Day07.Proofs` and about 0.7 s for `Aoc.Common.Proofs`), plus admitting
  the records (41 ms for all of `Day07.Proofs`'s terms), plus the prefix digest (one more
  digest pass over the non-proof content, which the entry's own digest already costs
  once), plus the proofs that missed. For the append: 0.6 to 0.8 s against 15.1 s.
- **Disk** [estimated]: records hold what entries' proof parts hold, so about as much again
  for proof namespaces: 2 MB for `Day07.Proofs`, 15 to 22 MB for the real
  `Aoc.Common.Proofs`. The main checkout's AoC check cache is 434 MB over about ten builds
  today **[measured]**; records follow the same eviction.
- **Writing** [estimated]: only new records are written, so an edit writes one proof's
  record and the namespace's entry, as today.
- **A cold check** [estimated]: writing every record once, about what writing entries costs
  (6% when measured in October, check-cache.md stage 2); the prefix digest on top. To be
  measured and logged in the performance log by the build.

## 7. Tests, and how a missed dependency would be found

- **A verify mode** (`check --recheck`, and an environment variable for tests): at every
  record hit, elaborate the proof as well, and compare the term's hash and the diagnostics
  with the record's; a difference is `E-CACHE-RECORD`, naming the theorem. This tests Claim F
  directly, and it also puts every reused term through the kernel.
- **Edit-sequence differential tests** (`crates/driver/tests/projects/check_cache.rs`): a
  fixture namespace taken through edits, comparing each warm check with `--no-cache` in
  diagnostics and hashes: append a theorem; edit a proof; edit a statement above another
  theorem; insert a lemma and use it; §2's shadowing probe; add an instance that makes an
  earlier search ambiguous or changes its choice; move an `auto`-eligible definition from
  below a theorem to above it; add a function named like a lambda's binder
  (`W-LAMBDA-SHADOW`); break a used lemma's proof (its users must become unfinished); undo
  each edit (the old records hit).
- **Counts**: the append re-elaborates exactly one proof (`Stats`), so the feature can't
  quietly stop working.
- **Validation**: a record whose referenced definition changed under an unchanged key is
  refused (built by hand in the test); corrupt, cut-short and foreign records are misses.
- **Fuzzing** (Overmind, later): mutate one declaration of an AoC namespace at random and
  compare the warm check with `--no-cache`.
- **`check --jobs`**: the fixtures above with two workers.

## 8. Stages

Estimates are agent time, from past actuals: SW-6310 (the cache's foreign-file rule) took
28 min on Opus against 60 estimated, SW-6316 (a helper that stopped `Aoc.Common` caching)
20 min against 50. Stage 1 is several times either.

| # | what | model | estimate |
|---|---|---|---|
| 0 | Measure the proof share over all of `aoc`, `tools/fmt` and `games/rogue` from one `STITCHWORT_TIMINGS=decls` run each (whole-project runs, so the verifier's or Overmind's), and list the per-declaration readers of the name table (row 7) | Sonnet | 30 min |
| 1 | Proof records as §5, with the blunt prefix digest: the record and its seal, the key, validation, the hook in the component loop, stats and `STITCHWORT_CACHE_DEBUG` lines (hit, or the first key part that differs), the verify mode, the tests of §7 | Opus, then a Fable review (it is a new caller of the kernel's trusted admission) | 90 to 120 min; review 30 min |
| 2 | Precision, only if stage 1's debug lines show misses that matter in real sessions: replace K4's whole prefix by what the proof's elaboration actually read (the declarations it resolved, the searches and scans it made, each a recorded question), keeping the whole prefix as the answer for any read the recorder can't describe. A statement or definition edited above a slow theorem that doesn't use it then leaves it alone | Opus; a short note first | 60 min note, 2 to 3 h build |
| 3 | The fresh part, only if measured to matter: load dependencies' entries without their proofs for a plain check (the part B split exists), or keep the session's prefix in the editor (incremental-recheck.md stage 4a) | Opus | 60 min each |

Stage 2's risk is only Claim F's (§5.3), which is why it can be precise where option C
could not afford to be.

## 9. Recommendation and end state

Build stage 1 after stage 0. The end state: `stitchwort check`, the editor and the
playground all re-check, after an edit, the definitions and statements of the edited
namespace (about a millisecond each) and only the proofs the edit can affect; a slow proof
is paid for when it or something above it changes, not on every edit to its file. Every
statement and definition is always what a fresh check makes it. `--no-cache` and the gates
are unchanged.

Not recommended: reusing definitions per declaration (options B and C). The gain is small
and the failure is the bad kind.

## 10. Calls I made, findings, and what I didn't verify

Calls (the orchestrator may revisit): proofs only, by the interface pass's own rule; a blunt
prefix digest first; validation by reference hashes at every hit; the verify mode under
`--recheck`; no shadow period, since the verify mode and the differential tests compare with
a fresh check directly (a shadow mode is cheap if Matt prefers one: write and validate
records, count would-be hits, use none).

Findings:

- **F1.** After an edit that leaves an error, nothing is cached for the namespace (D284), so
  every check while a proof is unfinished costs the whole namespace: 15.9 s then 15.1 s in
  §2. This is the common case in the edit loop and is most of what the AoC session feels;
  D4022 covers it.
- **F2.** `Instruction.equationHolds` takes 13.0 s and 282 million steps, "unfolding
  `Aoc.Common.Proofs.valueOr`" by its progress note. A proof that slow may deserve a look of
  its own, whatever the cache does.
- **F3.** A new definition silently hides a name that `import N (..)` brought, with no
  message (§2's probe); a named import gives `E-IMPORT-CLASH`. Perhaps intended; worth a
  ticket to confirm, since it changed a theorem's truth without a word.
- **F4.** incremental-recheck.md's stage 4b would be superseded by stage 1 here, and its
  decision 2 (kernel re-check of a replayed tail) by D4021.

Not verified: that K5's readers are only the two lints named in row 7, which I took from
the code's comments (`ItemInfo::function`, `ModuleState::referenced`); a probe that appended
`def area` below a lambda binding `area` printed no warning, so I haven't seen either fire
(stage 0 lists them;
anything else that a proof's elaboration reads of the name table outside the dependency pass
must be found or K5 must start as "the whole name table", which would make an appended
theorem miss everything, so this is the first thing stage 1 settles); that everything a
proof's elaboration leaves behind for the end passes (import-use marks for
`L-UNUSED-IMPORT`, on-demand library equations) is captured by the record, which the
differential tests would show; the write cost on a cold check; that the prefix digest can be
taken component by component with the tables' existing `encode_since` and marks
(`state/tables.rs:1-19` suggests so); the SW-4652 step-count variation near a limit (row 9).

## 11. Decisions for Matt

**D4020: Should the check cache reuse proofs one theorem at a time, so an edit re-checks
only the proofs it can affect?**
*The problem:* any edit to a file re-checks every declaration of its namespace. Appending a
5 ms theorem to day 7's proofs costs 15.1 s, 13.0 s of it one unchanged theorem (measured).
*The change:* each checked proof is saved on its own. On the next run the definitions and
statements are checked fresh, as now, and a theorem's saved proof is used when its text, its
freshly checked statement and everything checked before it (statements and definitions, not
other proofs) are unchanged. This reverses D278 ("not single declarations"), for proofs
only; definitions are never reused singly. *What it should do:* the append takes about 0.6
to 0.8 s instead of 15.1 s (estimated); editing one proof never re-checks another; an edit
to a definition or statement re-checks the proofs after it. Code-only namespaces are
unchanged (they take about a second). A wrong reuse could at worst hide an error or warning
inside one proof whose theorem is still genuinely proved; `--no-cache` and the gates would
still report it. **[rec: yes; one Opus lane of 90 to 120 min after a 30 min measuring step,
then a Fable review.]**

**D4021: Is a reused proof admitted on the cache's word, or checked again by the kernel each
time?**
*The problem:* a saved proof can be trusted as cache hits are today (D1660), or handed to
the kernel again on every run. *The change:* trusted, after two checks at each use: the
statement it proves is exactly the one just checked, and every declaration the proof
mentions is present with the same interface hash; `check --recheck` elaborates and
kernel-checks them all. *What it should do:* using day 7's saved proofs costs 41 ms trusted
against about 0.5 s if the kernel checks them again on every edit (measured: 512 ms of
kernel time for that namespace). The alternative buys independence from any bug in those
two checks, at about 3% of a cold check per edit. **[rec: trusted, as D1660; the kernel
re-check stays available under `--recheck`.]**

**D4022: Should proofs be saved from a file that still has an error elsewhere?**
*The problem:* today nothing is cached for a namespace with an error (D284), so while one
proof is being written every check re-checks all the others: 15.9 s and then 15.1 s for two
consecutive edits in the measurement. *The change:* a proof's record is written as soon as
that proof checks, whatever the state of the rest of the file; errors themselves are never
saved and are always produced fresh, which was D284's concern. A proof that uses a failed or
unfinished declaration is not saved. *What it should do:* the edit loop on a proof in
progress costs the proof being edited plus under a second, not the whole file each time.
Without this, D4020 helps only between two clean states of a file. **[rec: yes.]**
