# Review: check cache stages 1 and 2 (SW-6349)

Reviewed: stage 1 (SW-6330, `aa7da4630`, namespace-list questions) and stage 2
(SW-6331, `5d2444cdb`, proof records and `check --verify-cache`), against
`docs/proposals/cache-end-state.md` §4-5 and `declaration-cache.md`. The
question asked: does a warm check give what `check --no-cache` gives?

Method: read the code, then ran probe projects with the main checkout's
release binary (built 8 Dec 23:22, after the stage 2 merge), each edit checked
warm and with `--no-cache`, outputs and exit codes compared. No builds, no
test runs. Paper lane on Fable, 8 Dec 2026.

## Verdict

**Not yet "a replay equals a fresh check".** One stale accept is reproduced
(finding 1, two forms): a proof that reads a file with `include` is replayed
after the file changes, the check passes where `--no-cache` fails, and the
wrong result is then sealed into the namespace's entry. The kernel is not
misled: the replayed proof is a valid proof of the statement in the source
(Claim S holds, and I found no way round V1/V2). What fails is Claim F, and
only for inputs that are neither source text nor declarations.

Everything else I probed came out the same warm and fresh: a body edit with
the type unchanged, in the same namespace and in a dependency; a later
definition taking over a wildcard-imported name; an earlier theorem gaining an
open goal; an earlier proof gaining lifted helpers; two jobs; another target
list.

Stage 3 may start. Finding 1 should be fixed first or beside it in its own
small lane (it is on `main` now); findings 2 to 4 fit inside stage 3.

## Findings

| # | Finding | Kind | Severity | Evidence |
|---|---|---|---|---|
| 1a | A proof record's key doesn't cover a file its proof `include`s: the proof is replayed after the file changes | stale accept | **high** | probe |
| 1b | A namespace entry written after a replay forgets what the replayed proofs read (the include list): the next change to the file isn't noticed at all | stale accept | **high** | probe |
| 2 | Records carry no namespace-list questions, and an entry written after a replay holds only the questions of what was elaborated | key gap | medium (not reproduced) | code |
| 3 | `--verify-cache` reports no `E-CACHE-STALE` when the fresh check fails or can't be recorded, and can't see state a replay leaves out | verify coverage | medium | probe + code |
| 4 | Tests: none for an included file, for two jobs, or under the verify mode on each fixture (§5.5 asks for all three) | test gap | medium | file |
| 5 | A helper counts as private to a proof by a path prefix alone: an older definition `t.g`'s equation, made on demand in theorem `t`'s proof, would pass | exclusion not exact | low (not reproduced) | code |
| 6 | One record is kept per theorem: undoing an edit to a definition, or an earlier theorem flipping between failed and fixed, elaborates every later proof again | performance | low | probe |
| 7 | The prefix digest hashes the imports' debug output, file numbers included | performance | low (no miss seen) | code |
| 8 | `ProjectNames::syntax_error` records `Names(k)`, whose answer doesn't cover the syntax-error table | recorder | low | code |

Known and not re-reported: `stitchwort.yaml`, `STITCHWORT_LINTS` (SW-6347).

### 1. An included file is not in a proof record's key (high)

`proof_record_key` (`crates/elab/src/cache/proof_record.rs:312-460`) covers
the build, the closure, loaded library files, the prefix digest, the
component's source and its statements. `include "path"` reads a file while
the proof is elaborated (`crates/elab/src/project.rs:114-150`,
`read_include`, which notes it in `unit.include_trace`); nothing of that is in
the key or in the record, and V2 only looks at declarations.

**Form a.** Probe project (`P.A` imports `P.Lib`; `src/P/in.txt` holds `x`):

```
theorem viaFile: ∃ (n: Nat) => n = 1 := Witness (include "in.txt").length byComputing
```

Cold check passes and records the proof. Change `in.txt` to `xy`:

```
check cache: P.A: a miss: the included `src/P/in.txt` changed
check cache: P.A: elaborated
check cache: pr.P.A.viaFile: replayed
checked 2 namespaces of p1            exit 0
--no-cache: [E-REFL] ... `Std.Text.length "xy"` and `1` aren't equal ... exit 1
```

The namespace's entry noticed the change; the record didn't. The namespace is
then written again with the old proof, so the next run says
`P.A: reported from its entry, not loaded`, exit 0.

**Form b.** Worse, and without touching the file first. Cold check; edit
another theorem's proof (so `viaFile` is replayed and `read_include` never
runs); the entry written for `P.A` now has an empty include list
(`cache/mod.rs:1945` copies `include_trace`, which a replay doesn't fill).
Change `in.txt`:

```
check cache: P.A: reported from its entry, not loaded      exit 0
--no-cache: [E-REFL] ...                                    exit 1
```

So after any walk that replays an including proof, the namespace stops
watching the file at level 1 too.

What it can't do: prove something false. The statement is checked fresh, and
the replayed term is a real proof of it (here `Witness 1 …`). It is §5.3's row
1 ("a proof is reused that fresh elaboration would now reject"), with the
addition that 1b spreads it to the namespace's entry.

**Fix to ask for.** A record holds the includes its component read (the part
of `include_trace` added while it was elaborated, path and text hash); replay
checks them as `includes_unchanged` does (`cache/mod.rs:1281`) and, on a hit,
adds them to `include_trace`, so the entry written afterwards lists them. More
generally: every by-product of elaboration that a namespace entry's `PreOut`
keeps (`includes`, `questions`, and `dots`, `equations`, `needs_files`, which
I did not probe; `cache/mod.rs:2830-2845`) must be either in the record and
put back at replay, or shown not to depend on proofs. Test first: the include
probe above, both forms, failing before the fix (D3608).

### 2. Namespace-list questions and records (medium, not reproduced)

Stage 1 took the namespace list out of every namespace key and put the
questions asked into the entry. Stage 2's key says "K1: what the namespace's
key covers but its own text" (`proof_record.rs:398`), but neither the list nor
any question is in it, and a record holds none. So:

- a proof that asked a question (`own_namespace`'s `is_prefix`,
  `crates/elab/src/scope.rs:364`, on any qualified name) is replayed whatever
  the answer is now;
- the questions it asked are not in the entry written after the replay
  (`finish_recording`, `cache/mod.rs`, takes only what this run asked), the
  same shape as 1b. Design §4.1: "a namespace entry's list of questions is the
  union of its declarations' lists".

I couldn't turn it into a wrong result: the one route I found (a new
namespace `P.A.B` beside `def B.x` in `P.A`) is stopped by
`E-NAMESPACE-CLASH` on the definition, which is checked fresh, and the
dependency pass's reads end up in the closure and the component's `deps`,
both in the key. In my probes the proofs asked nothing the rest of the file
hadn't (2 questions cold, 2 after a replay).

**Fix.** With finding 1's: the record keeps the questions asked while its
component was elaborated (pause and resume around a component, as
`library.rs` does for a nested unit), replay asks them again and adds them to
the recording. Stage 3's read list is the natural home; until then, hashing
`Question::Whole`'s answer into the record's key is a one-line blunt cover.

### 3. `--verify-cache` coverage (medium)

- **Silent where it matters most.** `finish_proof_record`
  (`proof_record.rs:271-286`) returns before comparing when the fresh check
  failed, relied on an open goal, gave no diagnostics list, or couldn't be
  encoded. A record that would have been replayed in place of a now-failing
  proof is the worst case, and it gets no `E-CACHE-STALE`. Likewise the
  namespace's entry is only compared when the fresh namespace is clean
  (`cache/mod.rs:1626`). Probe: with 1a's stale record and entry in the
  cache, `--verify-cache` printed the `E-REFL` error and exit 1, and no
  `E-CACHE-STALE`. The exit code is right; anything counting stale records
  (Overmind's rolling verify, `Stats::proof_stale`) sees nothing. Ask: in
  verify mode, a record or entry found under the key whose fresh counterpart
  can't be made is `E-CACHE-STALE` too.
- **It elaborates everything, so it never sees a session in which earlier
  proofs were replayed.** What a replay leaves out of the session (1b's
  include trace, 2's questions) only shows up in the entry written after a
  walk. Verify does catch that entry later, by bytes: with 1b's entry and the
  file unchanged it reported `E-CACHE-STALE ... entry for P.A`, which is how
  Overmind would have found this. Worth saying in its doc: verify after a
  walk, not only after a cold fill.
- It compares records only under the key the fresh run computes, which is the
  intent; a key gap shows as a difference, as 1a would if the fresh check had
  passed with other bytes.

`check --recheck` reads no record (module doc) where §5.4 has it re-check
replayed terms with the kernel. That is stronger, not weaker; the `--recheck`
help text ("only elaboration is skipped") no longer describes proofs.

### 4. Tests (medium)

`crates/driver/tests/projects/check_cache/proof_records.rs` has nine tests,
all one namespace, one job, none with `include`. §5.5 asks for one edit per
row of §4.3, including "an included file (F)", each "under the verify mode,
with one job and two". Row F is the one that failed. Ask: the missing rows
that apply to stage 2 (F, a body edit in a dependency, the shadowing probe),
each also run with two jobs, and `--verify-cache` after every warm step
expecting no `E-CACHE-STALE`.

### 5. "Private to the proof" is a path prefix (low, not reproduced)

`encode_proof_record` refuses a definition made during the proof unless its
path starts with a member's path and a dot (`proof_record.rs:500-511`). That
enforces the exclusion of library equations and other definitions' time
functions (`Std.List.map.eq1` is under no theorem). It would not stop the
on-demand equation of an older definition named under the theorem (`t.g`
declared as its own item, `t.g.eq1` first asked for in `t`'s proof). Named
time functions are made before the component's base
(`module.rs:3100`, `ensure_named_times`), so they are outside the record and
covered by V2; in my probe (`cost.time` first named in a proof) the record
replayed and matched. Ask: decide by which item declared the definition
(`def_items`), not by its path.

### 6. One record per theorem (low, performance)

The store keeps the latest record for a unit (the cache folder held one
`pr.P.A.t` file after many edits). So: edit a definition (every later record
is rewritten), undo it: the namespace's entry for the old text may hit, but
after the next edit every later proof is elaborated once more. An earlier
theorem flipping between failed and fixed does the same each time (its status
is in the prefix, rightly). §4.8 gives records "the same" two-per-unit as the
playground's store; on disk it is one. Not wrong, only slower than §4.6's
"undo each" reads.

### 7. File numbers in the prefix digest (low)

`module.rs:468` hashes `format!("{:?}", f.module.imports)`, whose spans print
their `FileId`. If file numbering ever differs between two sessions over the
same sources, every record in the namespace misses. I saw no such miss
(adding and removing a namespace file, other targets, two jobs all hit). Ask:
hash the imports with `value_layout`-style relative spans and the file's
index in the namespace.

### 8. `syntax_error` records the wrong question (low)

`state/project_names.rs:265-268` records `Names(k)`, but `answer` for
`Names` hashes only the names table. A namespace that imports `k` has `k`'s
key in its own, so I see no stale case; the question and its answer should
still agree.

## What I checked and found sound

- **V2 and unfolding.** A dependency that isn't a sealed theorem is compared
  by `interface_hash`, which for it is the whole content hash
  (`crates/core/src/hash.rs:471-490`), bodies included, recursively. Probes: a
  theorem whose statement doesn't mention `f` and whose proof computes with
  it; `f`'s body changed with its type unchanged, in a dependency and in the
  same namespace: both re-elaborated and failed as `--no-cache` did.
- **V1** is in the key as well as in the record (statement hashes are hashed
  into the key and compared again).
- **Failed and unfinished dependencies**: V2 refuses a stand-in or an
  unfinished one; each earlier item's status is in the prefix; a component
  relying on an open goal is never written. Probe with `?` in an earlier
  theorem: same output warm and fresh.
- **Trusted admission**: the record's own definitions go through
  `admit_trusted_def` and `admit_trusted_group` (`check.rs:4349`, `:4472`),
  which keep the structural checks (references final or in the group, `case`
  placement); statements keep the type just checked, the record's copy is
  never installed; every record definition must have a body, so nothing can
  be admitted as an assumption; a refusal is undone (`forget_since`). No new
  kernel function. The trust is D1660's, as designed.
- **What can be in a record** is checked at write time, not assumed: final
  with a body, no marks, no data type, no built-in bound, no row for an older
  declaration, no position outside the theorem, no name but its helpers.
- **Generated names**: after edits that add lifted helpers to an earlier
  proof, `--verify-cache` found the later records byte-identical to a fresh
  elaboration.
- **Diagnostics**: lints are kept in the record and not run again; warm and
  fresh output matched in every probe.
- **`--jobs 2`**: a warm run with two jobs replayed the same records and gave
  the same result. A worker's record made against an unproved theorem in
  another namespace can't be used while that theorem fails: the failed
  namespace has no digest, so the key differs, and V2 refuses a stand-in.
- **Stage 1's recorder**: the tables are private, every accessor records, a
  scan records `Whole`, a nested library unit sets the recording aside. The
  unrecorded doc-link view is justified (links are worked out at every check
  and replay). No read outside the accessors found.

## Not done

- No run on `aoc/` or `tools/fmt`; no tests run (paper lane).
- `stitchwort.yaml`, `STITCHWORT_LINTS`: known gaps, not probed.
- `PreOut`'s `dots`, `equations` and `needs_files` after a replay: read, not
  probed (finding 1's fix asks for the general rule).
- Step-count variation near a limit (A3, SW-4652): not looked at.
- Lints whose text could depend on names declared later in the file: not
  probed.
