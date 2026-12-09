# Review: check-cache stage 3, the read recorder in shadow (SW-6353)

Reviewed: `lane/SW-6332` at 170ff0b9b (`git diff main...lane/SW-6332`), against
[../proposals/cache-end-state.md](../proposals/cache-end-state.md) §4.3 to §5.5 and §7 row 3,
and [SW-6349-cache-stages-1-2.md](SW-6349-cache-stages-1-2.md). Fable, 9 Dec 2026. Read-only,
plus probes with the lane's release binary on scratch projects (one job, own `--cache-dir`,
`STITCHWORT_CACHE_DEBUG=1`). No tests or builds were run; the lane's own test results are
taken as reported.

## Verdict

**Merge after fixes: findings 1, 2 and 3.** The change is safe for users as it stands: the
lists decide nothing, the kernel change alters nothing the kernel accepts, and the
`--verify-cache` changes are right. But the stage exists to produce evidence for stage 4,
and three probes show the evidence can't be trusted yet:

- a would-hit whose result changed is counted `agree` (finding 1);
- two kinds of read are missing from the lists, each shown as `differ=1` on a five-line
  project (findings 2 and 3), while the lane's tests and log say no list ever differed.

If the orchestrator would rather merge now and fix after (nothing depends on the lists),
that is defensible, on one condition: the "clean counters over some days" period that gates
stage 4 (§7 row 4) starts only once 1 to 3 have landed, with `SHADOW_FORMAT` bumped.

## Findings, ranked

| # | Severity | Finding |
|---|---|---|
| 1 | High | The fingerprint leaves out most of what a component makes, so a wrong would-hit is counted `agree` (reproduced) |
| 2 | High | A declaration's answer (its interface hash) leaves out parameter names, which named arguments read: `differ=1` (reproduced) |
| 3 | High | Loops `0..def_count()` / `0..data_count()` with `g.def(id)` inside are scans recorded as single reads; a declaration added later is on no list: `differ=1` (reproduced) |
| 4 | Medium | The net looks only at definitions mentioned by the new definitions' types and bodies: data types, and everything else the component made, are outside it |
| 5 | Medium | Row M (made on demand: library equations, `f.time`) is not recorded, and finding 1 hides its effects from the counters |
| 6 | Medium | What a component writes besides declarations (imports marked used, library files loaded, rows on earlier declarations) is in neither the list nor the fingerprint; stage 4 needs it, and stage 3 gives no evidence about it |
| 7 | Low | Kernel change: sound and adequate; three small points |
| 8 | Low | `--verify-cache`: the new rules are right; one residual for proof records, and a suppressed record is not counted |
| 9 | Low | `helper_keys` and `time_skips` are read unrecorded; `Ask::HelperKey` is never noted |
| 10 | Low | Answers for D and R are worked out when the component finishes, not when it reads |
| 11 | Low | `written` counts lists whose files end byte-identical; the "same list isn't written again" shortcut doesn't seem to fire |
| 12 | Low | No source-level test holds the accessor list (§4.3 asks for one); a recording isn't stopped on an unwind |
| 13 | Note | `--jobs`: counts are merged once and match one job (probed) |

### 1. The fingerprint is blind to most of what a component makes (High)

`shadow_fingerprint` (`cache/shadow.rs`) hashes, for each item of the component: its status,
the definitions in `item_defs[item]` (path, theorem flag, state, `def_hash`), and each
diagnostic's severity, code and message. It leaves out:

- definitions the component made that aren't in `item_defs` (a parameter default's
  `f.n%default` is one, shown below; generated equations, `%step`, time functions and
  derived instances are to check);
- data types the component declared (their hashes are never taken);
- table rows written (`Tables`), instances registered, names declared in the scope;
- anything `def_hash` ignores, which is exactly what the D answer ignores too (binder
  names, finding 2): the compare shares the recorder's blind spot;
- diagnostics' positions, labels and notes.

**Probe** (`p4`). `P.B`: `def zzscale (zzfactor: Nat) (zzbase: Nat): Nat := zzfactor * zzbase + zzbase`.
`P.A`:

```
import P.B (..)
def zzwithdefault (k: Nat) (n: Nat := zzscale (zzfactor := 2) (zzbase := 3)): Nat := k + n
def zzcall: Nat := zzwithdefault 100
theorem zzother: 1 + 1 = 2 := byComputing
```

Cold check, then swap the parameter names in `P.B` (`(zzbase: Nat) (zzfactor: Nat): Nat :=
zzbase * zzfactor + zzfactor`, the same term up to names), and check again:

```
sh.P.A.zzcall: the read list would miss: Def("P.A.zzwithdefault.n%default") has another answer
check cache shadow: would_hit=2 agree=2 differ=0 … would_miss=1 no_list=1
```

`zzwithdefault` would hit and is counted `agree`, yet the definition it made,
`zzwithdefault.n%default`, changed (the line above says so; `zzcall` went from 109 to 108,
confirmed with two `byComputing` theorems). With lists deciding, `zzwithdefault`'s old
record would be replayed and `zzcall` checked against the old default: a wrong program with
`differ=0`. `--verify-cache` over the same cache also reports `agree` for it.

**Fix.** Fingerprint everything the component made, by range, not by `item_defs`: every
definition in `base..def_count()` and data type in `base_datas..data_count()` (the range the
net already walks), the component's delta of `Tables` and of the scope's logs, and its
instance rows. Best is to hash the component's slice of what a namespace entry encodes (the
entry codec already carries names: `P.B`'s digest changed when the parameters were renamed),
so that `agree` means "a replay would give the same bytes". Add the probe as a test.

### 2. A declaration's answer leaves out parameter names (High)

`decl_answer` is state, stand-in flag, unfinished flag, interface hash and the rows dump.
The interface hash is up to binder names; named arguments (`f (x := 1)`) read them.

**Probe** (`p3`, and `p2` within one namespace). `P.A`: `def zzuses: Nat := zzscale
(zzfactor := 2) (zzbase := 3)` and `theorem zzusesNine: zzuses = 9 := byComputing`, with
`P.B` as above. After the same swap:

```
sh.P.A.zzuses: the read list would have hit, but checking gave another result (a read the recorder missed)
[E-REFL] Error: `byComputing` can't prove this        (zzusesNine: zzuses is now 8)
check cache shadow: would_hit=1 agree=0 differ=1 …
```

Counted here, because the caller's own term changed; where the change lands only in
something finding 1 leaves out, it is not. Record field names are covered (the data hash
has them: swapping two fields' names gave `would miss`).

This is a gap in the design's row D as well as the code: §4.3 says the interface hash
covers "its type, its body, its flags, constructors and fields".

**Fix.** Add to the D answer whatever the elaborator reads from a declaration that the
hash ignores: at least the parameter names of its type (and a data type's parameters); the
lane should list what else `Def`'s and `Data`'s accessors give that hashes skip (implicit
and `auto` marks if unhashed, the span where a diagnostic of a reader points at it). The
simplest sound choice is again the entry codec's encoding of the declaration, hashed. Amend
§4.3 row D to say so.

### 3. Counted loops are scans recorded as single reads (High)

On `main`, a loop over every declaration took `g.env.defs().len()`, which the lane's `defs()`
now records as a scan. The lane changed those calls to `def_count()` / `data_count()`
("not a read of any"), and the loop bodies call `g.def(id)`, which records each
declaration singly. So the list holds every declaration that existed (thousands of `Def`
questions when the loop starts at 0), and nothing for one added later, which is what such a
loop exists to find.

**Probe** (`p1`).

```
type Zzpoint = { zzx: Nat, zzy: Nat }
def zzfiller (n: Nat): Nat := n + 41
def zzget: Nat := { zzx = 1, zzy = 2 }.zzx
```

Cold check; insert `type Zzrival = { zzx: Nat, zzy: Nat }` above `zzget`; check:

```
sh.P.A.zzget: the read list would have hit, but checking gave another result (a read the recorder missed)
[E-CANNOT-INFER] Error: can't tell which record type this literal is
check cache shadow: would_hit=4 agree=3 differ=1 …
```

The loop is `records.rs:1016` (`with_field_names`). The same shape, each to be made a scan
or given an exact question: `abstract_types.rs:187`, `auto.rs:1581` (covered today only
because `earlier_candidates` beside it notes a scan), `equation_notes.rs:70` and `:207`,
`equations.rs:2239`, `library.rs:1301`, `module.rs:1026`, `opaque.rs:727`,
`reading.rs:1912`, `search.rs:702` and `:1832-1839`, `tailrec.rs:200`, `consume.rs:256`.
Some are fixed once the declaration they ask about is (`opaque.rs:727`, `tailrec.rs:200`,
`equations.rs:2239` look for a generated companion), and can say so as
`interfaces_declaring` does; the rest are scans.

**Fix.** Give `Env` an iterator over ids (`def_ids()`, `data_ids()`, and a ranged form)
that notes a scan, use it in every loop, and keep `def_count()` for sizes and marks only.
The source-level test of finding 12 should refuse `0..` or `..env.def_count()` ranges
outside the cache. Add the probe as a test.

### 4. The net is narrower than §4.3's (Medium)

`shadow_list` walks the type and body of each definition in `base..def_count()` and checks
only `Term::Def` mentions (`codec::references(t, &mut |d| …, &mut |_| {})`: the data
callback is empty). Not walked: data types the component declared (constructor field
types), validators and run bodies, and terms kept in rows (field and parameter defaults).
I found no case where a data type is mentioned without `Env::data` being called, so this is
a net with a hole and not a known miss; closing it is two lines.

**Fix.** Check data mentions against `kernel.datas` and row reads; walk the new data types'
constructors and every term the fingerprint of finding 1 covers.

### 5. Row M is not recorded (Medium)

The lane says so. What it means for the evidence: a component that makes a shared thing on
demand (a library definition's equations, `f.time`) has the made definitions in its own
range, so no question about them is on its list (`keys.retain(d.0 < base)`). If an edit
makes an earlier component make them first, this one still would hit, and its fingerprint
(finding 1) doesn't see that it no longer makes them: `agree`. Replayed for real, its
record would make them a second time. Not probed: I didn't find the surface syntax quickly.

**Fix.** `Made(key)` in `ensure_equations` and `crate::time`, as §4.3 has it, before the
counting period; the wider fingerprint will then show the case.

### 6. Writes that are in neither the list nor the fingerprint (Medium, stage 4's)

Elaborating a component also: marks imports used (`Scope::use_import`, read at the end by
`unused_imports`), loads library files on first need (not paused: the component that
triggers a load also records every read the library file's elaboration makes, usually
turning its list coarse), and may write rows keyed by earlier declarations. A component
that is hit and not elaborated does none of these. Proof records already carry
`used_imports`; the exact-list records of stage 4 must carry all three, and the shadow
compare should include them so that stage 3 measures them. Not a stage 3 defect on its own.

### 7. The kernel change (Low)

Checked: `Env::def`/`data` set a `Cell<u32>` stamp and push the id once per recording;
`defs()`/`datas()` note a scan with the caller's location; `get_def`/`get_data` replace
`defs().get(i)` in `check.rs`, `value.rs`, `reference.rs`, `pretty.rs`, `float.rs`,
`partial.rs`. Each replacement is the same lookup. The stamp is read and set only in
`env.rs` (`start_reads`, `def`, `data`) and initialised in `check.rs`'s two constructors
(grep of `crates/core/src`); nothing else reads `reading`, `recordings` or `scanned`. `Def`
derives only `Clone`, `Env` only `Default`: neither has `PartialEq` or `Hash`, so no
derived equality or hash can see the stamp. `Def` already held `Rc`s, so the `Cell` changes
nothing about threads: an `Env` could never be shared between `--jobs` workers, and the
elaborator's recording is a thread-local (the counts match across job counts, finding 13). The design is
conservative by construction: any access that isn't one id is a slice, and a slice is a
scan. Epoch wrap-around is handled. `docs/core.md`'s sentence is accurate and enough.

Small points:

- `Def: Clone` copies the stamp. A clone pushed during a recording would look already read.
  Only `push_copy_unchecked_for_tests` clones today; reset `read` in it, or implement
  `Clone` by hand with a fresh stamp.
- `Env::unproved_count`, `builtins()` and `registry()` read without a mark. Fine while only
  the library binds builtins; say so in the comment on the mark.
- `start_reads` silently replaces a recording. A debug assertion that none is on would
  catch a nested start.

The lane measured +1.1 to 1.5% with recording off on day 7's proofs, under its 2% gate.

### 8. `--verify-cache` (Low)

*Namespace entries.* `kept != entry && entry_holds(kept)`: `entry_holds` is `plan_entry`,
the same validation a plain check's plan makes, and everything it reads (the namespace
list's questions, included files, library file keys, foreign files) is the same after the
namespace is checked as before. So no entry a plain check would use is excused. The new
"kept, but checking gives none" error is right: an entry under the same key whose namespace
now fails means the key missed something.

*Proof records.* `pending.found` is kept only if `proof_record_holds`, asked in a session
where nothing was replayed. The lane names this limit and points at two other checks. The
residual: a record that holds in a warm session but not in the all-elaborated one is
neither compared nor reported.

**Fix (small).** Count records and entries found but not compared because they don't hold
(`verify_not_held=` in the shadow line or beside `proof_stale`), so a suppression is
visible in Overmind's runs.

### 9. Uninstrumented tables (Low)

`tables.helper_keys` is read at about 20 sites (`dot.rs`, `scope.rs:1345`, `lift.rs`,
`interfaces.rs:1710`, `opaque.rs:721`) with no note; `Ask::HelperKey` has an encoding and
an answer but nothing records it. A key's helper status is set by the component that
declares it, so a change shows as a change of that declaration, and I couldn't make a wrong
would-hit from it; but it is a read with no question, against §4.4's "never silent".
`caches.time_skips` is a memo keyed by a declaration whose hit notes nothing, against the
memo rule the lane applies to its neighbours. `default_dictionaries` is read for printing
only. **Fix:** note `HelperKey` in one accessor; `note_row` on a `time_skips` hit.

### 10. Answers taken at the end (Low)

`Ask::Def`/`Ask::Data` and instance answers are worked out in `shadow_finish`, after the
component ran. Names are corrected with `answer_before`, and instance rows with the write
log; declaration rows are not. A component that writes a row on an earlier declaration it
also read records the row as it left it, so its list never hits again (cost), and in
principle holds an answer it never saw. In my probes interface, type and instance
components did hit. **Fix:** answer from the write log as instances do, or at first read.

### 11. `written` (Low)

After a one-line edit to an unrelated definition, a run reported `would_hit=7 agree=5 …
no_list=1 written=6`, and the five agreeing lists' files were byte-identical before and
after. Either the comparison with `pending.found` never matches or the counter is wrong;
the log's "a list the same as the one found is no longer written again" doesn't hold in
this probe. Worth a test asserting `written` equals new plus changed lists.

### 12. Holding the accessor list (Low)

§4.3 asks for the fields to be private behind each accessor "with a source-level test that
fails if they are named anywhere else". `Scope`'s fields are private, but `impl Elaborator`
in `scope.rs` reads them directly in about 25 places, each relying on a hand-placed note
(I checked `candidates`, `aliases`, `extension`, the completion scans: they are noted), and
`rows_unrecorded()`, `Instances::rows()` and `def_count()` are open doors. Finding 3 came
through one. **Fix:** the test the design asks for: a list of the files and functions
allowed to name the fields and the unrecorded accessors.

Also: if `check_component` unwinds between `shadow_start` and `shadow_stop`, both
recordings stay on until the next component starts one. Harmless to results; a guard that
stops them on drop would keep the lists and memory clean.

### 13. `--jobs` (Note)

Same edit, same starting cache: one job and two jobs both gave `would_hit=7 agree=5
differ=0 replayed=2 would_miss=1 no_list=2 written=8 coarse=1`. The workers' counts are
added once (`add_stats`, `add_shadow_counts`), and the final pass over what they wrote adds
nothing.

## What I checked and found sound

- `answer_before`: a name the component itself declares is answered as before its first
  change in the log; the per-file import tables are set before any component and need none.
- The self-read filter (`d.0 < base`) and the coarse answer (the namespace's prefix digest,
  what is written above, each dependency's digest or key, the library files loaded): the
  blunt key's parts, as §4.4 says.
- A replayed proof is neither compared nor given a list: there is no fresh result.
- Memo hits in `result_heads`, `performs`, `consume`, `time_methods` note the declaration;
  `cong_candidates` and `decision_order` note a scan. `dot_heads` and `dot_failed` are
  emptied per declaration.
- Lists are written only for a component that checked, never under `--verify-cache` or
  after a cancel.

## Not done

- No run over a real project (`aoc`, `tools/fmt`): probes were five-line projects, as the
  brief required. The would-hit rate and coarse share are the lane's figures (233 of day
  7's 906 lists scan).
- Row M and the data half of the net were reasoned about, not probed.
- I did not read `consume.rs`, `time.rs` or `effects.rs` beyond the instrumented memo
  sites, nor every one of the about 125 remaining `defs()`/`datas()` call sites (each is a
  scan by construction).
- The kernel's acceptance and hashes being unchanged is from reading the diff (every hunk
  in `crates/core` is the mark or a like-for-like lookup); I ran no hash snapshot.
- Probe projects are in the lane's scratch folder (`sw-6353/p1` to `p4`) and aren't kept.
