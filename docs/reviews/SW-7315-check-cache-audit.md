# SW-7315: soundness audit of the check cache, since SW-6412

Fable paper lane, 19 Dec 2026. `main` at `b397a3ac7`; probes run with main's
release binary of 19 Dec 18:45 (a copy), each in its own project and
`--cache-dir`, `STITCHWORT_JOBS=2` (the counterexample also with one job).
Baseline: `docs/reviews/SW-6412-check-cache-records-review.md` (10 Dec).

## Verdict

**No false theorem, but one way for the cache to pass what a fresh check
rejects.** I found no path by which a stale entry admits a term the kernel
would not accept against the declarations as they now are: every reused
term is tied to its dependencies by content hash, and that held in every
probe. But "the same verdict as `check --no-cache`" fails in one place:

| # | Severity | Finding |
|---|---|---|
| 1 | **High** (differing verdict, reproduced) | Whether `auto` may use `arithmetic` is a switch set from the whole namespace's library needs (`Unit::omega_for_auto`), read with no question recorded. Remove the namespace's only use of `arithmetic` and a definition or theorem elsewhere in it that relied on the switch replays from its record: `check` passes, `check --no-cache` gives `E-AUTO-STUCK`. The pass is then sealed in the namespace's entry. |
| 2 | Explained, by design (SW-7057) | The stale hover was a **carried-over** entry: the editor carries entries across builds by default, and the `+nav+ty` entry it read was a copy of an older build's, marked not exact. Not a key hole. Carried chains never end, which is a decision for Matt. |
| 3 | Low | Two environment switches that change what elaboration gives are read directly and are in no key: `STITCHWORT_NO_EQUATIONS`, `STITCHWORT_DECIDE_BOTH`. |
| 4 | Hardening | Nothing forces a new field of `Unit` (or a new plain flag) to be classified as keyed, asked or not read, as `Options::cache_key` forces for options. Finding 1 is what that lets through. |

Everything else the brief listed holds, by reading and by probe (23 probes,
listed at the end): handler twins, derived readers, arm-by-arm decisions,
early-admission retries, decision procedures, opaque and `unfolding`,
library edits, `stitchwort.yaml`, the test cache. The miss cache (SW-7127)
was dropped and is not in `main`. SW-6412's ten findings were all fixed
(SW-6413 to SW-6417, SW-6416 for finding 5).

In finding 1 the kernel holds a correct proof (the replayed term was
checked when it was made, and `audit` passes), so no theorem is false. What
is wrong is that the source no longer checks from scratch while `check`
says it does, until the declaration's text changes or the cache is cleared.

## What changed since SW-6412

`git log --since='2026-12-10 03:00' -- crates/elab/src/cache crates/elab/src/reads.rs crates/driver/src/check_cache.rs`:
20 commits. The ones that change what is reused:

- SW-6413, SW-6414, SW-6415, SW-6416, SW-6417: the baseline's findings
  (module-item questions `OwnInstance` / `Declares` / `Referenced`, import
  marks by name, own-file position hashes, id-order admission, file names in
  import questions, name and path checks at definition-record replay).
- SW-6347: `STITCHWORT_LINTS` in every key (`modes()`).
- SW-6476, SW-6489: scans made only to word a diagnostic count only if the
  component reports one (`reads::for_diagnostic`).
- SW-6751: a group's replay waits for the declarations its run body names.
- SW-6524, SW-6530: store housekeeping (listing, two other builds kept).
- SW-7051, SW-7080: invariant wording; a generated `All` below a record's cut.

Outside those files, the features the brief names changed what a verdict
depends on; each is taken below.

## Invariants, per path of reuse

**1. A library file's entry** (`std.PATH`, `cache_lookup`, `library_keys`).
Invariant: the key covers everything elaborating the file reads. Enforced
by the key: modes (`modes()`: natives, compact literals,
`Options::cache_key()`, the navigation tag, the lints switch), the file's
path and text, and the keys of the files it needs; and by the stamp: the
core's text and the library's index of names (`library_interface`).
`Options::cache_key` destructures every option, so a new one can't be
forgotten. Probe p15 (a library definition's body edited through
`STITCHWORT_STD_DIR`): the theorem and the test that compute with it fail
warm as they do fresh.

**2. A namespace's entry** (`ns.NAME`, `namespace_cache_key`). Invariant:
the key covers the namespace's source, and of each namespace it depends on
exactly what its elaboration can see. Enforced by: the source hash; each
dependency's interface digest (the entry without sealed theorems' proofs,
positions, warnings, navigation) or its key where it has none; the names
`import D (..)` brings; and at a hit, before anything is admitted,
`library_unchanged` (the keys of the library files in its reach),
`includes_unchanged`, the project-list questions, and every outside
declaration by path and content hash (`decode`). The digest does cover a
dependency's library needs: in probe p13 a dependency's proof stopped
naming a lemma of `Nat/Arith.sw`, its digest moved, and the dependent's
entry missed. A theorem is referred to by its statement, so a proof edit
leaves dependents alone; a proof that becomes `?` or fails is an assumption
with its own hash, so it does not (p11, p12). An opaque definition's body
is in its hash, so `unfolding` across namespaces follows an edit (p10).

**3. A component's read list, definition record and proof record**
(`sh.`, `dr.`, `pr.`; `shadow.rs`, `def_record.rs`, `proof_record.rs`).
Invariant: a component's result is a function of its own text and of the
answers to the questions on its list, and every read of session state
outside its text asks a question (cache-end-state.md §4.3). Enforced by:
the accessors of `Scope`, `Tables`, `Instances` and the kernel
environment's read mark; the whole-table and search questions (`Abilities`,
`Skips`, `Reading`, `Deciders`, `Opaque`, `FieldNames`, `BranchEquations`,
`AliasMembers`, `Test`); the module-syntax questions (`OwnInstance`,
`Declares`, `Referenced`); the coarse `Scan`; the net (a declaration a
component's terms mention that is not on its list means no list is
written); and at replay V1 to V4 as the baseline describes. A record is
filed under the hash of its whole list, so it cannot be reached through a
list with one answer changed. **Where it fails: finding 1**, a read of a
plain field with no accessor.

The places that switch the recorder off are each paired with a question
whose answer is worked out again at lookup time, which I checked:
`decision_procedures` (`Ask::Deciders`, answered by `deciders_before`, so
it follows positions, reach and the `instance` mark: p4, p9),
`result_head` (a row read of the declaration), `none_opaque`
(`Ask::Opaque`), the instance hints (`note_scan` first), `dot.rs:2428`
(a note in a diagnostic), `reading.rs`, `equation_notes.rs`, `records.rs`
(`unrecorded_unless`, each under its own question).

**4. Entries carried over from another build** (`usable`, `cache_read`;
check-cache-across-updates.md). Invariant: only kernel soundness is
claimed, not "what this build's elaborator would make". Enforced by: the
`exact` flag in the sealed stamp; a carried hit only with carrying on, and
through the kernel's checks again unless the kernel side's fingerprint is
this build's; every entry written in a session that carried anything is
stamped not exact (`carried_anything`), and proof records, read lists,
equation and type-index entries are not written there at all; records and
`eqs.` units are exact-only at a hit (`exact_hit`). There is no laundering:
I read the flag byte in SW-7057's saved cache (finding 2). The command line
needs `--carry-over` (or `STITCHWORT_CARRY_OVER=1` at a terminal); the
editor has it on for a project on disk (`lsp/src/source.rs`,
`carries_over`).

**5. Cached equations** (`eqs.` units, `equations_entry.rs`). Unchanged
since SW-4955's review but for SW-6397 (9 Dec, before the baseline).
Invariant as there: same statement as fresh, filed under its own
definition, exact-only, undone whole on refusal. Not re-audited.

**6. The miss cache** (SW-7127). Not in `main`: dropped on measurement
(`f1b8a67af`); `scope.rs` has no `misses` set. Nothing to check.

**7. The test cache** (`test_run.rs`, `result_key`). Invariant: a test's
result is a function of its content hash (which covers every definition it
runs, theorems by statement), the goals it relies on, and the Rust that
evaluates (`evaluation_fingerprint`). Probes p1 and p14 with `stitchwort
test`: a field swap in another namespace flips the test to failing, none
from the cache.

## The features the brief names

- **Handler-removal twins** (SW-7250, SW-7275, SW-7294, SW-7298): made in
  `crates/rt/src/direct/handlers.rs` and `crates/native` when code is
  compiled to run; they never enter the kernel environment, a hash or an
  entry. Runtime only. `STITCHWORT_DIRECT_HANDLERS` is not in the test
  cache's key, which matters only if the pass miscompiles.
- **Derived readers as casts of one getter** (SW-7299, `%F`, `%get`): made
  in the data type's own component, so they are part of its definition
  record; users reach them through content hashes, which are Merkle (a
  reader's hash covers the getter it names). p1: a field swap makes
  `first (MkPt 1 2) = 1` fail warm in the type's namespace and in the one
  importing it. p22, p23: a hand-written `Pt.x` added or removed gives
  `E-DUPLICATE` or a clean check warm as fresh.
- **Arm-by-arm decisions** (SW-6921): the decided `match` is a helper of
  the component, in its record; each arm's decision reads its procedures
  through `Ask::Deciders` and the definitions it unfolds through the
  kernel's read mark. p5, p6: making the arm's proposition opaque, in the
  same namespace or a dependency, fails warm as fresh.
- **Early-admission retries** (SW-6966): the retry is of the same
  declaration's body (`Decl::preadmitted`, `lift.rs`), so the "unrelated
  line" is inside the component's own text, which the key covers. It is a
  determinism bug of elaboration, not a cache dependence.
- **`auto`'s facts and `arithmetic`'s library** (SW-7000): finding 1.
- **Library changes**: path 1 and 2; p15.
- **`stitchwort.yaml`**: lint levels and `check: open-goals` are applied to
  the diagnostics after the cache, not stored in it (p2: a level raised to
  `error` fails warm; p3: `open-goals: error` fails warm).
- **Opaque and `unfolding`**: in the content hash (p1, p10).
- **Names, imports, extensions**: p17 (a second file of the namespace
  shadows an import), p18 (a `(..)` import gains a clashing name), p20 (a
  second extension method `Pt.norm`): the errors appear warm as fresh.

## Findings

### 1. `auto`'s arithmetic switch is read unrecorded (high: differing verdict)

`module.rs:592` sets `self.unit.omega_for_auto = self.needs_reach_omega(&needs)`
from the namespace's needs, found from all of its syntax. `auto.rs:1027`
(`from_facts`) reads it with no `reads::note`. It is in no component's text
key, read list or coarse answer. So a component whose `auto` argument was
proved by `arithmetic` keeps replaying after the declaration that brought
`arithmetic`'s library into the namespace's needs is gone. Replay's
dependency check (V2) refuses the record only when the library files the
proof names are not loaded at all (probe p7, one namespace: sound by that
accident); when a namespace it depends on loads them, the record is
admitted.

Reproducer (probe p8; `stitchwort.yaml` is `sources: [src]`):

`src/Probe/B.sw`
```
namespace Probe.B

import Std (Nat)

theorem gapB ∀ (low high: Nat) (below: low < high): 0 < high - low := arithmetic
```

`src/Probe/A.sw`
```
namespace Probe.A

import Std (Nat)
import Probe.B (gapB)

def per (n d: Nat) [auto ok: d ≠ 0]: Nat := n / d

def quotientPastTwice (n d: Nat) (big: 2 * d > 4): Nat := per n d

theorem gapPositive ∀ (low high: Nat) (below: low < high): 0 < high - low := arithmetic
```

1. `stitchwort check --cache-dir C`: `checked 2 namespaces`, exit 0.
2. Delete the theorem `gapPositive` from `A.sw`.
3. `stitchwort check --cache-dir C`: `checked 2 namespaces`, **exit 0**.
   With `STITCHWORT_CACHE_DEBUG=1`: `dr.Probe.A.quotientPastTwice:
   replayed`, then `Probe.A: written`. A third run reports `Probe.A` from
   its entry.
4. `stitchwort check --no-cache`: `[E-AUTO-STUCK] can't decide d ≠ 0 here`
   at `per n d`, **exit 1**.
5. `stitchwort check --cache-dir C --verify-cache`: two `E-CACHE-STALE`
   (the record of `quotientPastTwice`, and the entry of `Probe.A`);
   `differ=1 def_stale=1`.

The same through a proof record (probe p21): replace `quotientPastTwice` by

```
theorem viaPer ∀ (n d: Nat) (big: 2 * d > 4): n = n :=
  let q := per n d
  byComputing
```

and the theorem's proof replays where a fresh check rejects it.

**Fix (Sonnet, small; Opus review of the diff).** Record the read: a new
`Ask` (say `ArithmeticForAuto`) noted in `from_facts` where the switch is
read, answered with the flag when the list is written and with
`self.unit.omega_for_auto` when it is looked up (both happen after
`module.rs:592`); bump `SHADOW_FORMAT`. Tests: p8 in
`crates/driver/tests/projects/check_cache/def_records.rs` and p21 in
`proof_records.rs`, each showing the warm check equal to the fresh one and
`--verify-cache` clean. D4097's answer for SW-7000 (try `arithmetic`
everywhere, loaded on demand) would remove the switch, but a file loaded
part way through a component makes its record unwritable, so the question
is the fix to make now whichever way D4097 goes.

### 2. SW-7057 is carry-over, as designed; carried chains never end

In the cache saved for SW-7057
(`scratchpad/SW-7057-stale-cache/cache/check`), builds `6782c72f…` and
`736dbb83…` both hold `std.Nat.Divides` under the same three keys.

| Entry | 6782… | 736d… | `exact` byte (offset 183) |
|---|---|---|---|
| `std.Nat.Divides` | 80,972 bytes | 81,179 bytes | 01 in both |
| `std.Nat.Divides+nav` | 101,918 | 102,224 | 01 in both |
| `std.Nat.Divides+nav+ty` | 115,361 | 115,361 | **00 in both** |

The two `+nav+ty` files differ in 77 bytes only: the kernel-side and
build names in the stamp (bytes 87 to 151) and the 32-byte seal. So each
build elaborated the file itself for the command line's flavours and got
different terms from the same text (the elaborator changed how the
statement reads), while the flavour the editor's hover reads was copied
from build to build, checked again by each kernel and stamped not exact.
The hover showed the older elaborator's reading,
`((x => (x.decEq 0).holds) …).toNat`; `check --index` showed this build's.
That is what `--carry-over`'s help says can happen ("a new … reading of a
statement can be hidden"), and nothing was wrong with a key. Of 395 `std.`
entries sampled per build, 218 were exact and 177 carried, so this was the
general state of that folder, not one entry.

What the design does not say is when a carried entry is ever replaced:
each build carries from the last, a session that carried anything writes
only carried entries, so in a long-lived folder the editor's flavour stays
an old build's for as long as the source is unchanged.

**Fixes.** (a) Sonnet: `lsp::aoc_navigation_matches_check_index`
(`crates/cli/tests/server/lsp.rs`) starts the real server on a copy of
`aoc/` on disk with a cache folder kept across builds
(`target/tmp/lsp/aoc`), and the disk source carries over
(`lsp/src/source.rs`, `carries_over`, default `true`; the in-memory test
source already returns `false`, for this reason, since SW-4567). It and any
other test that compares the editor with the command line need the server
started with carrying off (a switch for tests) or a cache folder per build.
Close SW-7057 with this explanation. (b) A decision for Matt, below.

### 3. Two environment switches outside every key (low)

`STITCHWORT_NO_EQUATIONS` (`equations.rs:2593`, "a profiling aid that
changes results") and `STITCHWORT_DECIDE_BOTH` (`auto.rs:1975`) are read
with `env_flag` where they act, not through `Options`, so `modes()` doesn't
hold them. A cache filled with one set and read without it (or the other
way) gives entries the current run wouldn't make. Both are developer aids.
**Fix (DeepSeek):** add both to `modes()`, as SW-6347 did for
`STITCHWORT_LINTS`; a source-level test that `env_flag(` in `crates/elab`
appears only in a listed set of files.

### 4. No guard for a new plain field (hardening)

`Options::cache_key` destructures `Options`, so adding an option without
deciding whether it is in the key doesn't compile. `Unit`, `ModuleState`
and `Session` have no such guard for the read recorder: a field read
straight from `self.unit` during elaboration asks nothing. `omega_for_auto`
is the only one I found that decides a result (I went through `Unit`'s
fields, `ModuleState`'s, and the readers of `module.items`, `library_reach`,
`equation_reach` and `auto::visible` outside `module.rs`; the rest are the
namespace's own constants, diagnostics, or answered through a question).
**Fix (Sonnet, with finding 1):** a destructuring function over `Unit`
beside `Unit::mark` that names, for each field, how the cache covers it
(the text key, a question, or "not read while a component is elaborated"),
so the next flag has to be classified.

## Decisions for Matt

- **Should a carried-over entry ever expire in the editor?** Today it is
  carried from build to build without end (finding 2). Options: leave it
  (the one-off "carried over" message is the warning); or have the editor
  elaborate carried units again in the background once it is idle and
  replace them with exact entries. My recommendation is the second, as a
  backlog item: the editor then converges on what `check` shows.

## Not checked

- Each §4.3 accessor one by one, and whether every loop over a `Logged`
  table records a scan: taken from the baseline and SW-6353.
- `--jobs` workers against the one-job walk beyond the probes (all ran with
  two jobs, the counterexample also with one); the editor's `GatedCache`
  and the playground's `LayeredStore`.
- The kernel's trusted admission and `Tables::replay` bodies.
- `include`d files, `@[reading]` theorems and walk lemmas by probe (read
  only).
- Whether Overmind's rolling check runs `--verify-cache` after edits; it
  is the net that sees finding 1 (`differ`, `def_stale`), but only when run
  after such an edit.

## Probes

All in `scratchpad/SW-7315/` (`probe.sh NAME [check|test]`: cold check of
`NAME/v1` into a new cache, `v2` laid over it, warm check, `--no-cache`
check, `--verify-cache`, and a diff of the warm and fresh output).

| Probe | Edit | Warm = fresh |
|---|---|---|
| p1 | constructor fields swapped; a definition made `opaque` (two namespaces; also `test`) | yes |
| p2 | `lint: levels: match-lambda: error` added to `stitchwort.yaml` | yes |
| p3 | `check: open-goals: error` added | yes |
| p4 | the module's `Decidable` instance removed | yes |
| p5, p6 | an arm's proposition made `opaque` (same namespace; a dependency) | yes |
| p7 | the only `arithmetic` use removed, one namespace | yes (record refused: library not loaded) |
| **p8** | the same, with a dependency that uses `arithmetic` | **no: warm passes, fresh fails** |
| p9 | the instance moved below its use | yes |
| p10 | an opaque definition's body changed, seen through `unfolding` in a dependent | yes |
| p11, p12 | a dependency's proof becomes `?`; becomes wrong | yes |
| p13 | a dependency's proof stops naming a library lemma | digest moves, dependent's entry misses |
| p14 | field swap, `stitchwort test` | yes |
| p15 | a library definition's body edited (`STITCHWORT_STD_DIR`) | yes (`check` and `test`) |
| p16 | fields of one constructor swapped, positional pattern | yes |
| p17 | a second file of the namespace defines an imported name | yes |
| p18 | a `(..)` import gains a clashing name | yes |
| p20 | a second `(..)` import adds the same extension method | yes |
| **p21** | p8 through a theorem's proof | **no: warm passes, fresh fails** |
| p22, p23 | a hand-written `Pt.x` added; removed | yes |

(p19 was a badly made probe, an orphan instance, and shows nothing.)
