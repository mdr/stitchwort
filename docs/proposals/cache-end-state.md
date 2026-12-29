# The check cache's end state: an edit re-checks what read the edited thing (SW-6329)

**Status:** design note, 8 December 2026, Fable paper lane. Asked for by Matt (8 Dec, in
chat): "I do want you to trust the cache, and I think we need to get smarter at caching
stuff. We should have a cache design that lets us check a fairly minimal set of things as
definitions change." Nothing is built. One decision for Matt, D4023, at the
[end](#11-decision-for-matt); everything else is the orchestrator's call and is listed as
such in §10.

**Built so far:** stage 1 (SW-6330) and stage 2, proof records with the blunt key and
`check --verify-cache` (SW-6331; as built in
[check-cache.md](check-cache.md#as-built-proof-records-sw-6331)). Day 7 with a theorem
appended: 6.5 s to 0.75 s **[measured]**, against under 1 s estimated in §7.
Stage 3, the recorder in shadow (SW-6332 and its follow-ups). Stage 4 for
proofs (SW-6401): a proof record is filed under the hash of the read list
its check wrote and found only when every answer on that list holds, within
and across namespaces; up to three lists are kept per text. Day 7 with a
body edit to a definition no proof reads: 26 of 28 proofs elaborated and
6.52 s before, none and 0.71 s after **[measured]**. Stage 5 (SW-6402,
D4023), switched on: every other component (data types, definitions,
instances, tests, recursive theorems) is reused from a definition record
the same way, so an edit elaborates only what read what changed. An edit
to `Constraint.linear` in `Aoc.Common`, checking day 7: 459 components
elaborated and 6.78 s before, 51 and 3.70 s after; its undo 4.78 s before,
1.66 s after **[measured]** (as built in
[check-cache.md](check-cache.md#as-built-definition-records-sw-6402)).
Library-name questions deciding for namespace entries (D3989's stage 2, the
other half of stage 4) are not built.

Marks: **[read]** read in the code (file:line, at `1ce0a577f`); **[measured]** measured
today with main's release binary on a probe project in the lane's scratch folder,
`STITCHWORT_JOBS=2` (§2), or by a named source; **[estimated]** my reasoning, including
everything computed from measured figures; **[looked up]** a fact about another system,
with its source (§3); **[not verified]** where I stopped.

It is one design over seven earlier notes and says which of their sections it replaces
(§9): [check-cache.md](check-cache.md), [check-cache-trust.md](check-cache-trust.md),
[interface-digest-cache.md](interface-digest-cache.md),
[narrow-cache-stamp.md](narrow-cache-stamp.md) (D3989),
[cache-namespace-list.md](cache-namespace-list.md) (D4019),
[declaration-cache.md](declaration-cache.md) (D4020 to D4022),
[incremental-recheck.md](incremental-recheck.md) and
[parallel-checking-stage-3.md](parallel-checking-stage-3.md). It takes D4019 to D4022 as
decided and doesn't reopen them.

## 1. In short

**The problem.** The cache decides by namespace. A namespace is re-checked whole when its
text changes, and so is every namespace above it when the edit changes anything but a
proof. In the probe, adding `+ 0` to the body of `Aoc.Common.Range.size` changed the
meaning of 6 declarations out of 1,078, which take 7 ms to check; the cache re-checked all
five namespaces, 34 s of work, among them one unrelated 13 s proof in day 7 **[measured,
§2]**. Three notes this week each fix one face of this (D4019 the list of namespaces, D3989
library names, D4020 proofs within a namespace), each with its own recorder.

**The change.** One mechanism. While a declaration is checked, the checker writes down
**what it read**: the names it looked up, the declarations whose contents it looked at, the
instances it searched for, and any wider look around (a scan), each with a hash of the
answer it got. The result is saved with that list, as a **record**. On a later run the
record is used again when the declaration's own text is unchanged and every question on its
list still gets the same answer. Because a question about another declaration is answered
with a hash of that declaration's *interface* (a theorem's statement; a definition's type
and value), a declaration that was re-checked and came out the same doesn't disturb
anything that read it: the re-checking stops there. A read the recorder can't describe
exactly is written down as a coarser question ("anything in this namespace so far"), never
left out.

Namespace entries stay as they are, as the fast path: when nothing a namespace can see has
changed, one key comparison loads it or leaves it unloaded, as today. Records are what
happens instead of re-checking the whole namespace when that comparison fails.

**What it should do** (the probe: `Aoc.Common`, `Aoc.Common.Proofs`, day 7 and its proofs;
1,078 declarations, 35.3 s of checking; each row is every declaration of that kind edited
in turn; times are the sum of the measured checking times of what would be re-checked, so
the fixed 0.1 to 0.5 s of loading and the replay itself come on top **[estimated from the
measured graph and timings, §2]**):

| edit | today | proofs by record, blunt key (stage 2) | proofs by what they read (stage 4) | definitions too (stage 5) |
|---|---|---|---|---|
| one proof in `Aoc.Common.Proofs` (544 theorems) | 613 declarations, 18.9 s | that proof: median 4 ms, mean 35 ms, plus 0.7 s of statements | the same | the same |
| a definition's body in `Aoc.Common` (226) | all 1,078, 35.3 s | about 35 s (every namespace above misses) | median 1.1 s, mean 3.9 s | median 15 declarations, 0.14 s; mean 53, 3.0 s |
| a definition's body in `Aoc.Common.Proofs` (69) | 641, 34.4 s | the proofs after it | median 1.3 s, mean 2.3 s | median 12 declarations, 1.2 s; mean 2.2 s |
| a definition's body in day 7 (18) | 46, 15.6 s | 15.5 s | median 2.0 s, mean 7.2 s | the same times, half the declarations |
| a new namespace anywhere (D4019, stage 1) | everything | nothing but itself | | |

The means are held up by the few slow proofs that really do use what was edited
(`Instruction.equationHolds`, 13 s): nothing sound can skip those.

**What it costs in trust.** For a proof, nothing beyond D4021: a reused proof is validated
against the statement just checked, so a missed read can at worst hide an error or warning
inside that proof. For a definition there is no such second check, so a missed read would
replay a definition that means what the source meant *before*, and everything about it
would agree with the old meaning until `--no-cache` or the verify mode (§6) showed it. That
is the same kind of trust a namespace's entry asks for today, at a finer grain, and it is
the one decision here (D4023). It is built last, after the same recorder has run for weeks
under proofs, where its mistakes are harmless and are counted.

## 2. Measurements

**The probe [measured].** A copy of `aoc`'s `Aoc.Common`, `Aoc.Common.Proofs`,
`Aoc.Common.Tests`, `Aoc.Year2026.Day07` and `Aoc.Year2026.Day07.Proofs`; a cold
`check` with `STITCHWORT_TIMINGS=decls`, then `stitchwort hash --json --uses`, which lists
every kernel declaration with its content hash, the hash without proofs, and the
declarations its terms mention.

| namespace | source declarations | of which theorems | checking | of which theorems |
|---|---|---|---|---|
| `Aoc.Common` | 242 | 16 | 0.77 s | 0.03 s |
| `Aoc.Common.Proofs` | 613 | 544 | 18.90 s | 18.81 s |
| `Aoc.Common.Tests` | 177 (tests) | 0 | 0.07 s | |
| `Aoc.Year2026.Day07` | 18 | 0 | 0.05 s | |
| `Aoc.Year2026.Day07.Proofs` | 28 | 24 | 15.50 s | 15.50 s |

1,078 source declarations (a group that refers to itself counts once) make 3,123 kernel
declarations with their helpers. A declaration is mentioned by a median of 2 others, a mean
of 5.3, at most 214; 292 are mentioned by none.

**One real edit [measured].** `def Range.size … := range.to + 1 - range.from + 0`, then
`check` and the hash listing again. All five namespaces were elaborated again
(`Aoc.Common.Proofs` 18.5 s, `Aoc.Year2026.Day07.Proofs` 15.1 s, of which
`equationHolds` 13.1 s). 6 of the 1,078 declarations have a different hash: 2 in
`Aoc.Common`, 2 in `Aoc.Common.Proofs`, 2 tests; together 7 ms of checking. The simulation
below predicted 6, with one wrong each way (a helper counted under another owner).

**Every edit, simulated [estimated from the measured graph and timings].** For each
declaration `X` in turn (script and output in the lane's scratch folder, `analyse.py`):

- *interface changed*: `X`; every definition or data type that mentions one whose interface
  changed (a definition's hash covers what it refers to); a theorem only if its written
  statement names one.
- *to re-check*: `X` and everything that mentions a declaration whose interface changed.
- *today*: every declaration of `X`'s namespace, and of each namespace above one whose
  digest moved.

The figures are §1's table. Quartiles of the re-check set for a body edit in `Aoc.Common`:
5, 15 and 55 declarations of 1,078, at most 531. Treating every theorem that uses a changed
declaration as changed itself (an upper bound that is certainly too high: statements don't
name the lemmas their proofs use) gives a mean of 125 declarations; treating none as changed
gives 51.

**What the simulation leaves out.** It counts *mentions in the checked terms*. The read
lists of §4.3 also hold what was looked at and not kept (a candidate tried and rejected),
and scans, which start coarse. So stage 4's real figures will be worse than the table until
the scans are narrowed (stage 6), and how much worse is what stage 3's shadow run measures
before anything depends on it. Earlier predictions of this kind have run high
(`walk`, `byFacts`, stage 2's loading gain), which is why the stages each measure first.

**From the earlier notes [measured there].** Appending a theorem to day 7's proofs: 15.1 s,
of which the new theorem is 5 ms (declaration-cache.md §2). Adding a namespace: every
namespace re-checked, `check Aoc.Year2026.Day07` from about 2 s to about 100 s
(cache-namespace-list.md §1). Adding a library name: every entry everywhere misses
(narrow-cache-stamp.md §2.5). A namespace's definitions and statements without its proofs:
3.7% of its full check for `Aoc.Common.Proofs`, about 1.3 ms a theorem
(declaration-cache.md §2). Replay: about 20 ms a megabyte of entry.

## 3. How other systems do this [looked up, 8 Dec 2026]

| system | unit | what is recorded | early cutoff | check on the cache itself |
|---|---|---|---|---|
| **rustc** queries | a query (roughly, a fact about one item) | every read of one query by another, "since every access from one query to another has to go through the query context"; there is an escape hatch (`with_ignore`), and `eval_always` queries for untracked inputs | yes: a re-run query whose result hash is unchanged is marked green, and what read it isn't re-run | results loaded from disk are re-hashed for a rotating 1 in 32, or all with `-Zincremental-verify-ich`; a mismatch is an internal error |
| **Salsa** | a tracked function call | its dependencies, with the revision each last changed; a memo may be marked as having an untracked read, and is then re-run every revision | yes, "backdating": an equal result keeps its old changed-at revision | none found |
| **Shake**, and *Build systems à la carte* | a build rule | "verifying traces": the hashes of the dependencies used last time | yes; the paper names the property, and "minimality" (a task runs at most once, and only if it depends on a change) | a lint mode, which "does not catch missing dependencies" |
| **Bazel** | an action; a Skyframe node | declared inputs' digests; dependencies registered through `env.getValue` | yes, "change pruning" | sandboxing, because without it "Bazel doesn't know if a tool uses undeclared input files" |
| **Lean 4** | a module (`.olean`); in the editor, a command | Lake: a trace of input hashes per module. With the new `module` system a file's `.olean` is split so that changes to "proofs, comments, and docstrings" don't rebuild importers | per module only | `lean4checker` replays `.olean` files through the kernel on request |
| Lean's language server | a command, then a tactic step (4.9) | nothing: it reuses the snapshots before the edit and "reprocess[es] at least everything from the point of change downwards" | no | |
| **Agda** | a module (`.agdai`) | the source's hash and each import's interface hash | per module | |
| **Rocq** | a file (`.vo`); `.vos` holds the file with opaque proofs skipped | file dependencies | a file compiled against `.vos` doesn't see `Qed` proofs | `coqchk`; `.vos` is for development only (fewer universe constraints) |
| **Isabelle/PIDE** | a command | nothing: assignments are kept "on a common prefix that is not affected by the edits", and later commands are run again | no; proofs are forked | |

Sources: rustc-dev-guide, "Incremental compilation" and "Incremental compilation in detail"
(rustc-dev-guide.rust-lang.org/queries/), and `rustc_query_impl/incremental.rs` for the
1 in 32; the Salsa book (salsa-rs.github.io/salsa/reference/algorithm.html) and
`database.rs` for `report_untracked_read`; Mokhov, Mitchell and Peyton Jones, *Build Systems
à la Carte* (JFP 2020), §2.1, §2.3, §5.2 to §5.4, and Mitchell, *Shake Before Building*
§2.3.3 (both read through a text proxy; section numbers not re-checked), shakebuild.com/manual;
bazel.build/reference/skyframe and bazel.build/docs/sandboxing; the Lean reference manual,
"Source Files and Modules" and "Lake", release notes 4.9.0 and 4.22.0, and the API docs of
`Lean.Language.Lean`; Agda's `Agda.Interaction.Imports` source (2.7.0); the Rocq reference
manual, "Rocq commands"; Wenzel, *Asynchronous User Interaction and Tool Integration in
Isabelle/PIDE* (ITP 2014) §3.3.

**What this design takes.** From the build-systems paper, the shape: a record is a verifying
trace, and early cutoff follows from answering with hashes of results. From rustc, the two
habits that make it safe in practice: reads go through an accessor that records them, and a
standing check re-computes cached results and compares. From Salsa, the explicit "untracked
read" marker, which is §4.4's coarse answer. From Rocq and Lean's module system, what this
codebase already has: a proof is outside its file's interface. No proof assistant in the
table re-checks less than "the rest of the file" after an edit to a definition; the proof
edits are where they all cut off, as the interface digest does here. Going finer for
definitions is the build systems' territory, and is why stage 5 has its own decision.

## 4. The end state

### 4.1 Two levels, one recorder

- **Level 1, the namespace's entry** (today's, unchanged in role). Its key covers the
  namespace's own text, the configuration, each dependency's interface digest, and, in place
  of the two whole lists it covers today, the questions its declarations asked about the
  project's namespaces (D4019) and the library's names (D3989). A match replays the entry or
  leaves the namespace unloaded (`plan_skips`, `crates/driver/src/project.rs:506` **[read]**).
- **Level 2, records.** On a miss the namespace is *walked* (§4.5): its names and the order
  to check in are worked out fresh, as now, and each declaration in turn is replayed from
  its record if every recorded read has the same answer, and elaborated otherwise. Then the
  entry is written again as today, with its digest, and the namespaces above meet the same
  two levels.

The unit of a record is what the checker already checks as one operation: a *component* of
the namespace's dependency graph, usually one declaration, sometimes a group that refer to
each other (`crates/elab/src/module.rs:5-40`, the loop at `:513` **[read]**). "Declaration"
below means that.

There is one recorder, used at both levels. A namespace entry's list of questions is the
union of its declarations' lists, less the questions about the namespace itself. So D4019's
and D3989's recorders are not separate things to build and keep in step: they are the name
part of §4.3, at namespace grain.

### 4.2 What a record holds

1. **Its key**: the build, modes and limits (`Options::cache_key`), the namespace, the
   declaration's path and file, and its source text with positions left out.
2. **Its read list** (§4.3): questions, and one hash over the answers.
3. **What checking it wrote**: its kernel declarations with their helpers (`t.%matchN`,
   `f.%step`, equations and derived instances made with it), its rows in the elaborator's
   tables, the names it settled, its warnings and hints, its navigation records, the import
   items its lookups used, the library equations and time functions it was the first to ask
   for. This is the write-set the session's journal already indexes for a whole unit
   (elaborator-state.md §4.8.3, "a cache entry is the write-set of its unit"), cut at the
   declaration's start and end, in the format library files' entries and the per-definition
   equation segments already use (`crates/elab/src/cache/equations_entry.rs:1-37`
   **[read]**: one segment per definition, its own dependency header, replayed through
   `admit_replayed`). Other declarations are named by path and interface hash, never by
   number; spans are relative to the declaration's first token.
4. **Its interface hash**: the digest pass of interface-digest-cache.md run over this
   write-set alone (sealed proofs, positions, warnings, navigation and proof-private helpers
   left out).
5. The seal: checksum, the directory's salt.

A record is written only for a declaration that checked fully: no error, no open goal, not
relying on one, every declaration it made final (declaration-cache.md §5.4). It is written
as soon as that declaration checks, whatever the rest of the file does (D4022).

Two kinds differ only in what is validated at a hit (§5): a **proof record**, for a
component of theorems whose proofs the interface pass may leave out (the rule of
`crates/elab/src/cache/deferral.rs` **[read]**), whose statements are checked fresh first;
and a **definition record**, for everything else (D4023).

### 4.3 The reads, and the one place each is recorded

Each row is a kind of read, the question written down, what the answer's hash covers, the
single accessor that records it, and what is written when the question can't be put
exactly. "Private" means the fields move behind the accessor, with a source-level test that
fails if they are named anywhere else (the pattern of cache-namespace-list.md §4.2).

| | read | question | answer | recorded in | if it can't be exact |
|---|---|---|---|---|---|
| N | **a name looked up**: short and qualified names, constructors by short name, dot-call candidates, imports and `(..)` tables, extensions, the names the compiler builds (`f.eq2`, `…Cong`, `Std.List.<method>`) | D3989's probes (`Key`, `Namespace`, `Followers`, `Short`) for library names; D4019's (`Namespace`, `Prefix`, `Owner`) for the namespace list; the same `Key` and `Followers` for the namespace's own names and its imports' | what was found: the keys, each with its kind; or nothing. A lookup that finds nothing is recorded like any other | `Scope`'s read methods (`crates/elab/src/scope.rs`: `resolve`, `resolve_any`, `resolve_short`, `candidates`, `followers_named`, `get`, `visible_extension`, about a dozen), where every lookup already marks the import it used (`use_import`, `:686` **[read]**); `ProjectNames` (D4019); the library index's view (D3989) | `Names`: a digest of every name the namespace can see |
| D | **a declaration looked at**: its type, its body (unfolding, case trees), its flags, constructors and fields | `Decl(path)` | its **interface hash** (`hash::interface_hash`): for a sealed theorem the statement, for anything else the whole content; references inside it are hashed by *their* interface hashes, so all that its body can reach is covered. What else an opaque definition brings to one that lists it in an `unfolding` clause is in no hash (SW-6177) and is part of the answer about it: the closure of its own list, each by path and interface hash (SW-9114). Left out are the sealed definitions of its own home: which of those a declaration in an abstract type's home unfolds, with all that they bring, is a question of its own, `Sealed(path)` (SW-9047). Plus whether it is finished, a stand-in for a failure, or still pending; its rows in the tables keyed by a declaration; and what the elaborator reads of it that the content hashes leave out (SW-6353 finding 2): the binder names in its type, which named arguments `f (x := 1)` read, its marks (instance, fold, opaque, tailrec, export, parameter default, hidden proof, stated), and for a data type the names of its parameters, indices, constructors and fields, and their implicit, braced, record and eta marks. Positions are left out (a reader's diagnostic pointing at it is the reader's) | the kernel environment's accessor, `Env::def` and `Env::data` (`crates/core/src/env.rs:153` **[read]**; `Ev::def` and `Globals::def` go through it), which marks the declaration as read by the current operation | always exact |
| R | **a table row** keyed by a declaration (records, interfaces, readings, rule sets, walk tags, field and parameter defaults, match columns, and the rest of `Tables`, `crates/elab/src/state/tables.rs:44-135` **[read]**) | the `Decl` of the row's key | the declaration's rows are hashed into its answer | the table kinds' `get` (`state/table.rs`: every table is one of four kinds, each with one read path) | |
| I | **an instance searched for** | `Instance(interface, type head)` | the row found (the instance's `Decl` answer and its `valid` flag), or none | `Instances`, the wrapper that already owns every write to that table (elaborator-state.md §4.8.4) | `Scan(instances)` |
| S | **a scan**: any loop over definitions, a namespace's range, a sequence table, or all names. Today: `auto`'s decision procedures and hints (`auto.rs`), the reading scan (`reading.rs`), congruence candidates, the alias fallback, nearest-name notes | `Scan(what, where)`: `where` is the namespace so far, a dependency, or the library in reach | a digest of the interfaces in that place: the running digest of what this namespace has admitted (declaration-cache.md's K4), a dependency's interface digest, the reach's file keys | the slice accessors (`Env::defs()`, `datas()`, `namespace_defs`, the tables' iterators, `Scope::keys` and `rows`), each call saying what it scans for | this *is* the coarse answer; §4.4 |
| P | **a position**: "is this lemma written above me, in my file" (`auto_eligible`, `module.rs:3621` **[read]**) | part of the scan that asked | each member with its file and whether it is above | `auto_eligible` | as S |
| F | **a file**: `include`, a position kept in another unit's file | `File(path)` | its text's hash | `read_include`'s hook (there today) and the encoder's foreign-file table (SW-6310) | |
| M | **something made on demand and shared**: a library definition's equations, a time function (`f.time`), made by whichever declaration names it first | `Made(key)` | made already, or not | `ensure_equations`; a time function is a name made on demand, so its question is row N's (`Key`, through `Scope::get`) | |
| W | **the module's own items**, which are syntax worked out before any component is checked: which items it declares, their names and instances, and the names its text writes | `OwnInstance(interface path, item)`, `Declares(name)`, `Referenced(key)` | yes or no, from the collected item list and the reference walk | `Elaborator::module_declares`, `item_declares_instance`, `warn_if_hides_constructor` (deriving leaves out an instance or name the module writes itself, and `W-CTOR-HIDES` asks whether the file writes the hidden constructor) | `Scan` |
| O | options, modes, limits, the build, the core | in the key | | `Options::cache_key`, which destructures `Options` | |

Three things about the list.

**Why interface hashes and not something finer.** The answer to `Decl(f)` covers everything
`f`'s content can reach, so facts worked out from `f` once and kept (its evaluated type in
`Def`, `result_heads`, `performs`, `consume`, the time tables in `state/caches.rs`
**[read]**) are covered by the read of `f` that led to them. A finer answer ("only `f`'s own
text") would need each of those memo tables to carry read lists of its own, which is where
rustc and Salsa put most of their machinery. The price is that a declaration which only
mentioned `f` in a type is re-checked when `f`'s body changes. Stage 8 narrows that with a
second mark where bodies are read, if the counts ask for it.

**Memo tables that outlive a declaration** (`Caches`, `state/caches.rs`). Rule: a table
keyed by a declaration marks that declaration as read on a hit (`result_heads`, `performs`,
`consume`, `time_*`); a table that keeps the result of a scan records the scan again on a
hit (`cong_candidates`, `decision_order`, `default_dictionaries`, which already carry the
"world" they were worked out in); the dot-call tables are emptied before each declaration
already (`forget_dot_calls`). The verify mode is what holds a new table to this.

**A net under row D.** Before a record is written, every outside declaration its terms
mention (the walk that builds an entry's dependency list today) must be on its read list. If
one isn't, the recorder has a hole: the record is not written and the miss is counted
(`Stats`), as a refused replay is today.

### 4.4 Reads that can't be described: coarse, never silent

Every accessor in §4.3 has a default: a read it can't put as an exact question records the
coarse one for its row. There are three, and together they are today's rule:

- `Scan(everything, this namespace so far)`: the running digest of what was admitted before
  this declaration;
- `Scan(everything, each dependency)` and the library reach: today's key;
- `Names`: every visible name, D3989's and D4019's `Whole`.

A record whose list is only these is exactly declaration-cache.md's proof record with its
blunt key. So the first build needs no recorder for anything fine (stage 2), and every later
step replaces a coarse question with a finer one in one accessor. Each such step can only
turn a miss into a hit; whether it may is the soundness question of §5, asked of one
accessor at a time. `STITCHWORT_CACHE_DEBUG` names the first question whose answer changed
on every miss, so the coarse question that costs the most is always known, and stage 6 is
driven by those counts and not by a list drawn up beforehand.

What starts coarse and will matter **[estimated]**: `auto`'s decision-procedure search. It
selects by the `instance` mark, so `Scan(instances)`, a running digest of instance rows
only, removes nearly all of its misses: adding or editing an instance is rare. Congruence
lemmas are found by a built name, so they become `Key` questions. Error-only scans
(nearest names, hidden extenders) record a coarse question only if they run in a declaration
that then succeeds, which the counts will show.

### 4.5 Checking a namespace: the walk

After a level 1 miss, for namespace `N`:

1. Enter the names, run the dependency pass, load the library files it needs, order the
   components. All fresh, as today (`module.rs:456-510`); it is syntax and costs
   milliseconds.
2. For each component `c`, in order:
   1. If `c` is a proof-record component, check its statements now (the kernel's
      `declare_def`).
   2. Find the records filed under `c`'s key. For each, ask its questions of the session as
      it stands, with everything before `c` already in place, replayed or fresh. All answers
      equal: go to 3. Otherwise the debug line names the first that differs.
   3. Validate (§5.1), then admit through `Elaborator::admit_replayed`, the one place a
      replay reaches the kernel, and put back the rows, names, warnings, navigation and
      import marks. Then run the same status logic a fresh component gets: whether it now
      relies on an open goal is a walk over the live terms and is never stored
      (interface-digest-cache.md §2.3).
   4. No record fits: elaborate `c` as today, with the recorder on. If it checked, write its
      record.
3. The end passes over the whole namespace (doc links, unused imports, the lints that ask
   what nothing refers to) run fresh, as now.
4. If the namespace is clean, write its entry and digest as today.

Nothing in the walk decides what *could* be affected. It asks each declaration's own
questions again. That is what makes a missed case fail towards re-checking: SW-6327's probe
(a new `def helper` at the end of the file takes over a name that `import P.Lib (..)`
supplied) changes the answer to `twice`'s question "what is `helper` here?", so `twice` is
elaborated, its interface hash changes, and `twiceTwo`, which read `twice`, follows.

### 4.6 Early cutoff

There is no separate step for it. `c` is elaborated because one of its answers changed; what
read `c` asked `Decl(c)`, whose answer is `c`'s interface hash; if `c` came out with the
same interface, every such answer is what it was.

- A proof is edited: the theorem's statement is its interface, so nothing else in any
  namespace is elaborated. The namespace's digest is unchanged, so the namespaces above hit
  at level 1.
- A definition's body is edited and its value changes: declarations that looked at it are
  elaborated. Among them, a theorem whose statement doesn't involve it keeps its interface,
  and it stops there; a definition built on it has a new interface, and it goes on to that
  one's readers. The namespace's digest changes, so each namespace above is walked, and in
  each only the readers are elaborated: `Aoc.Common.Range.size`'s 6 declarations, not five
  namespaces.
- A comment, a moved declaration, a renamed local: the text key ignores positions, so the
  record is found, and it replays with its spans moved.
- A namespace below has an error or an open goal: it has no digest, so today everything
  above is elaborated on every edit (interface-digest-cache.md §4). With records the
  namespaces above are walked and replayed, except the declarations that read the failed
  one, whose answer is now "a stand-in". That note's stage D (keeping a digest across a
  `?`) is no longer needed for speed.

### 4.7 The kernel environment and what a declaration makes

- **Ids.** Records name declarations by path and hash, and replay gives each the id this
  session has next, as entries do (P4 of interface-digest-cache.md §2, relied on since a
  plain `check` began leaving namespaces out).
- **Helpers** are part of their owner's write-set and replay with it. A proof's helpers are
  private to it (D3736) and never in an interface.
- **Failed helpers** (SW-6316, SW-6321). A failed attempt leaves what it declared in the
  environment, failed and bodiless, and one such leftover makes the whole namespace
  uncacheable today. A record is not written for a component that leaves one, so the damage
  is that component alone; but the namespace's entry is still lost and the namespace walked
  every run. SW-6321 should be settled as "a failed attempt removes what it declared"
  (`Kernel::forget_since` to a mark taken at the attempt), which this design assumes and
  doesn't depend on.
- **Shared, made on demand** (row M). Which declaration makes `f.time` or a library
  equation depends on who names it first, which the cache already has to work around per
  namespace (`cache/mod.rs:66-75` **[read]**). With row M the rule is the same one as
  everything else: the maker's record holds it; a later reader recorded "made already"; if
  the maker is elaborated again and no longer makes it, the reader's answer changes and it
  makes it.
- **The trusted admission** stays `admit_replayed` and the five `admit_trusted_*` functions
  (check-cache.md, "As built (stage 3)"). Records are a new caller of it, more often, with
  smaller pieces. No new kernel function.
- **The read mark in the kernel crate.** Row D needs `Env::def` and `Env::data` to note
  "read in the current operation": a number stored on the declaration and a list of the
  declarations first touched, started and taken by the elaborator around each component. It
  changes no rule and nothing the kernel accepts, so `docs/core.md` needs a sentence, not a
  section; it is in the trusted crate, so it gets the Fable review a kernel change gets. Its
  cost on the evaluator's hot path is not known: stage 3 measures it first and doesn't ship
  it above about 2% of a cold check **[estimated; not measured]**. If it is too dear, the
  fallback is to record a declaration where its id is *obtained* (rows N, R, I and S) and
  rely on the interface hash's reach for the rest, with the net of §4.3 under it.

### 4.8 `--jobs`, the editor, the playground

- **`check --jobs`.** A worker's proof job is the ordinary check of a namespace in its own
  session, so it walks, reads and writes records like any other. Records are files named by
  their content's key, and encoding is deterministic (258 entries byte-identical across
  processes **[measured, parallel-checking.md, 22 Nov]**), so two workers writing one record
  write the same bytes. The interface pass skips proofs and touches no proof record; it may
  use and write definition records, whose results don't depend on any proof (Lemma B′; the
  interface pass's digests equal the full check's in 291 of 291 `aoc` namespaces **[measured
  there]**). For that, a theorem's answer in row D is its statement's hash and whether it is
  a stand-in, not whether its proof has been checked yet. A record written in a worker
  against a theorem whose proof then fails is harmless for the reason entries are (W′,
  parallel-checking-stage-3.md §5): in the session that reports, that theorem is a stand-in,
  the answer differs, and the record isn't used.
- **The editor and the playground** get all of this through the stores they already use
  (`GatedCache`, the playground's `LayeredStore`, which keeps two entries per unit so an
  undo hits; records get the same). incremental-recheck.md's stage 4b (capture the tail in
  memory and replay it with moved spans) is this, on disk, with no second mechanism.
- **A plain `check`'s plan** is unchanged: it works at level 1.

## 5. Soundness

### 5.1 What is validated at every hit

- **V1** (proof records) the record's statement hashes equal those of the statements this
  run just checked;
- **V2** every declaration the record's terms mention is present, finished, not a stand-in,
  with the recorded interface hash (a subset of the read list, checked on its own because
  Claim S rests on it alone);
- **V3** this build, these modes and limits;
- **V4** checksum and salt.

### 5.2 Three claims

> **Claim S (what the kernel holds).** If a record is admitted, the kernel would accept its
> terms in this session.

By V2 to V4 and Lemma W (the kernel's verdict on a term depends only on the term and the
declarations reachable from it, by their interfaces), as in declaration-cache.md §5.3. It
doesn't depend on the read list at all. It holds for both kinds of record. So no missed read
can make the kernel hold an ill-typed definition or a theorem without a valid proof of the
proposition its recorded statement states.

> **Claim F (same as a fresh check).** If a record's key matches and every recorded read has
> its recorded answer, elaborating the declaration now would produce the record.

Elaborating a declaration is a function of its text and the options (the key), of the
answers to its reads, and of the module's own items — which items it declares, with their
names and instances, and the names its text writes, all worked out from the source before
its first component is checked (§4.3 W) — with nothing carried over from earlier
declarations (metavariables are
emptied after each component, each has its own budget, generated names are numbered within
their owner: declaration-cache.md §3 row 9). Run the recorded elaboration and a fresh one
side by side: they ask the same first question; it is on the list, so it gets the same
answer; so they go on the same way. It rests on:

- **A1. Every read is recorded.** The accessors, the private fields, the source-level
  tests, the net of §4.3.
- **A2. An answer's hash covers what the reader could learn from it.** For names, the
  resolved keys and kinds; for declarations, the interface hash's reach and the rule for
  memo tables; for scans, a digest of everything scanned.
- **A3. Determinism.** The known exception stands: step counts vary slightly with what was
  checked before (SW-4652), so a declaration within a fraction of a percent of its limit can
  pass in one run and stop in another. That is true between a cold and a warm check today.

> **Claim M (meaning).** Every statement and definition in the session is what a fresh check
> of today's source would make it.

For a session with **proof records only**, M holds with no reference to read lists:
definitions and statements are elaborated fresh every time, and V1 ties each reused proof to
the fresh statement. For **definition records**, M is Claim F for those records: it holds as
far as A1 and A2 do.

### 5.3 What a missed read could do, at worst

| where the read was missed | what happens | how far it spreads | found by |
|---|---|---|---|
| in a proof (any stage) | a proof is reused that fresh elaboration would now reject or warn about (a search became ambiguous, a lemma it found by scan is gone) | nowhere: nothing reads a proof, the theorem is proved (S) and says what the source says (V1) | verify mode; `--no-cache`; the gates |
| in a definition or a statement-carrying declaration (stage 5) | the definition replayed is what the source meant before: it calls the old `helper`, uses the old instance | everything that reads it is checked against it and agrees with it, so the project is consistent about the *old* meaning; a program runs the old code, a theorem is about the old definition | the same, and nothing else: no later check contradicts it |
| in a namespace entry's questions (D4019, D3989; stage 1 and 4) | the namespace is loaded or left out as it was | as the row above, for the whole namespace | the same |
| in V2's walk over a record's terms | a term is admitted on trust that the kernel would refuse | the cache's existing trust boundary (D1660), reached more often | `--recheck` (the kernel checks every replayed term) |

Rows 2 and 3 are the same failure at two grains, and row 3 is already accepted (D4019). The
difference is the number of accessors that must be right: four call sites for the namespace
list, about a dozen for library names, and for definitions all of §4.3. That is the whole
case for ordering the stages as §7 does: the recorder is finished and measured under proofs,
where row 1 is the worst that can happen, before a definition depends on it.

Under every row: `--no-cache` and every gate never read the cache (D286), so nothing here
can make a gate pass.

### 5.4 The verify mode

`check --verify-cache` (check-cache-trust.md §5 designed it for entries as D2802; `check
--help` doesn't list it today **[read]**, so it is to build): every unit and every
declaration is looked up as usual, then elaborated from source anyway, with the recorder on.

- If the lookup was a hit, the fresh result is compared with the stored one: the write-set's
  bytes, the interface hash, the diagnostics. A difference is `E-CACHE-STALE`, naming the
  declaration and printing both read lists. This tests Claim F directly, on a cache with a
  real history.
- Hit or miss, the fresh read list is compared with a second fresh run's in the tests
  (recording must itself be deterministic).
- It writes nothing and costs a `--no-cache` check.

Where it runs:

- **In the differential tests**, on every fixture (§5.5).
- **On Overmind, after each rolling cycle**, over the `aoc` and `tools/fmt` caches it keeps
  from commit to commit. Each pushed commit is then a real edit sequence applied to a warm
  cache, and every hit is checked. This is narrow-cache-stamp.md's shadow idea with the
  repo's own history as the fuzzer.
- **Sampled, in ordinary runs** (the orchestrator's call; I'd start with it off): re-check
  one hit in N of the cheap declarations and compare, as rustc does for 1 in 32 of what it
  loads.
- `check --recheck` keeps its meaning (the kernel checks every replayed term, and digests
  are recomputed) and extends to records unchanged.

**Shadow before use.** From stage 3 on, every record carries its exact read list beside the
blunt key that actually decides. Whenever the blunt key misses and the exact list says "would
have hit", the elaboration that follows anyway is compared with the stored record. A
difference is a recorder bug, counted and reported, at no cost: the miss was happening
regardless. Definition components record and compare in shadow from the same stage, long
before stage 5 lets them hit.

### 5.5 Tests

In `crates/driver/tests/projects/check_cache.rs`, each a small project taken through edits,
comparing the warm check with `--no-cache` in diagnostics and hashes, under the verify mode,
with one job and two:

- declaration-cache.md §7's sequences (append a theorem, edit a proof, edit a statement
  above another theorem, insert and use a lemma, break a used lemma, undo each);
- **one per row of §4.3**, each an edit that changes exactly one answer and must re-check
  exactly the readers: SW-6327's shadowing probe (N); a body edit two definitions below a
  theorem that computes with it (D, through the hash's reach); a field default (R); a new
  instance that makes a search ambiguous, and one for an unrelated type that must re-check
  nothing (I); an `auto`-eligible lemma moved from below a theorem to above it (P); an
  included file (F); the first asker of `f.time` deleted (M);
- **cutoff**: a body edit that leaves the value's hash unchanged re-checks one declaration
  (`Stats`); a definition edit re-checks, in a namespace above, only the readers;
- **fail closed**: a test-only read through each accessor's unclassified path records the
  coarse question; the source-level tests on the private fields; a record whose terms
  mention something not on its list isn't written;
- cache-namespace-list.md §6 and narrow-cache-stamp.md §7 as written, since stages 1 and 4
  are those designs.

A **mutation fuzzer** for Overmind (later, Sonnet): pick a declaration of a corpus project
at random, mutate it (change a body, swap two declarations, add a name drawn from the names
the corpus looks up, add an instance), and compare a warm check with `--no-cache`.

## 6. Costs [estimated unless marked]

- **A walk where everything hits**: the fresh names and ordering, the validation (an
  answer is a hash lookup; a thousand declarations with some tens of reads each is tens of
  thousands of lookups, some milliseconds), and the replay, about 20 ms a megabyte
  **[measured, declaration-cache.md §2]**: 0.1 s for `Aoc.Common.Proofs`. Until statements
  have records (stage 8), their fresh check too: 0.7 s there **[measured there]**.
- **Recording**: a store on each declaration access and a set insert on each name lookup.
  Unknown; stage 3's gate. Off when no cache is in use, so `--no-cache` and the benchmark
  don't pay.
- **Disk**: records hold what entries hold, once more, plus read lists (some kilobytes
  each): about as much again as today's cache, 434 MB for the main checkout's `aoc`
  **[measured, declaration-cache.md §6]**. Same eviction; two records kept per declaration.
- **A cold check**: writing every record, about what writing entries costs (6% when
  measured in October), plus the recorder.
- Each stage logs its before and after in the performance log (D3444).

## 7. Stages

Each ships alone and is useful alone. Estimates are agent time from past actuals in this
code: SW-6310 (28 min on Opus against 60), SW-6316 (20 against 50), SW-4707 (the digest's
stage A: 43 against 90), SW-4714 (about 45), SW-4719 (61 against 75). The figure given is
what I expect, not a padded one.

| # | what | model | expect | what it buys |
|---|---|---|---|---|
| 0 | **Measure** (SW-6328, widened): the proof share over `aoc`, `tools/fmt`, `games/rogue`; §2's simulation over the whole of `aoc` and `tools/fmt` (the script is in the lane's scratch folder and needs only `hash --json --uses` and a timings run, both whole-project, so the verifier's or Overmind's) | Sonnet | 30 min | the table of §1 for real projects; the prediction to hold stage 4 to |
| 1 | **The namespace list as recorded questions** (D4019, cache-namespace-list.md §4), built as the first use of the shared recorder: questions in the entry's sealed header, validated in replay, plans and workers | Opus; Opus review of the reader list | 40 min | a new AoC day or scratch file re-checks only itself: about 100 s to about 2 s for a one-day check **[estimated there from measured figures]** |
| 2 | **Proof records with the blunt key** (D4020 to D4022, declaration-cache.md §5): the record format of §4.2 with a read list that holds only §4.4's coarse questions; the walk; records written past errors elsewhere; `check --verify-cache`; the edit-sequence tests | Opus, then a Fable review (a new caller of the trusted admission) | 75 min, review 20 | editing or appending a proof re-checks that proof: 15.1 s to under 1 s on day 7 **[estimated there]**; 18.9 s to a median 4 ms plus 0.7 s on `Aoc.Common.Proofs` **[estimated, §2]** |
| 3 | **The recorder, in shadow**: the accessors of §4.3 (N with D3989's probes, D, R, I exact; S, P coarse), the kernel crate's read mark with its cost measured first, the memo-table rule, the net; exact lists written beside the blunt key for theorems *and* definitions, deciding nothing; would-hit comparisons counted; the debug line | Opus; a Fable review of the accessor list and the kernel-crate change | 90 min, review 30 | nothing visible. The would-hit rate on real edits, which is stage 4's gain measured before it is relied on; D3989's shadow mode for free |
| 4 | **Proofs hit by what they read**, once stage 3's counters are clean over some days of Overmind's verify runs: the exact list decides for proof records, within and across namespaces; library-name questions decide for entries (D3989's stage 2) | Opus | 45 min | a definition or statement edit re-checks the proofs that read it, wherever they are: a body edit in `Aoc.Common` from 35 s to a median of about 1 s **[estimated, §2]**; a new unused std function re-checks one file (narrow-cache-stamp.md §1) |
| 5 | **Definition records** (D4023): the exact list decides for every other kind of declaration; statements stay fresh | Opus, then a Fable review | 60 min, review 30 | a code namespace's edit loop re-checks the edited definition and its readers: `Aoc.Common`, 0.8 s of elaboration to a median 0.14 s **[estimated, §2]**; namespaces above an edit no longer re-elaborate their definitions |
| 6 | **Narrow the scans**, in the order the debug counts give: `Scan(instances)`, congruence lemmas as `Key`, `auto`'s eligibility, lazy error scans | Sonnet, one accessor a lane | 30 min each | stage 4's and 5's figures approach §2's simulation |
| 7 | **Library files**: digests for std files (interface-digest-cache.md stage B), then records inside a library file | Opus | 60 min each | a std proof edit stops at its file; a std body edit re-checks its readers |
| 8 | **Only if measured to matter**: a second mark where bodies are read, so a reader that never unfolded `f` depends on `f`'s type alone; records for statements; the session's unchanged prefix kept in memory in the editor (incremental-recheck.md stage 4a) | Opus | 45 min each | |

Order: 0 beside 1; then 2; 3 can start beside 2 (it touches the recorder and the kernel
crate, 2 the walk and the record) but merges after it; 4 waits for clean counters; 5 waits
for D4023 and for 4 to have run clean; 6 and 7 as slots allow. Stages 1 to 3 change the
entry header or the record format, so their `FORMAT` bumps land one after another.

## 8. End state, in a paragraph

`stitchwort check`, `check --jobs`, the editor and the playground share one cache with two
levels. A namespace nothing has touched is loaded, or left unloaded, on one key comparison.
A namespace something has touched is walked: each declaration is replayed from its record
unless its own text changed or a question it asked while being checked (a name, a
declaration's interface, an instance, a scan) now has another answer; a re-checked
declaration whose interface comes out the same disturbs nothing that read it. A read that
can't be put exactly is recorded as a coarser question. Proof records are also validated
against the freshly checked statement. `--no-cache` and the gates never read the cache;
`check --verify-cache` re-checks everything and reports any hit that differs from a fresh
check, and runs on Overmind over a cache with history.

## 9. What this supersedes

| note | section | now |
|---|---|---|
| check-cache.md | §4.1 and D278 ("per namespace, not per declaration") | superseded for project namespaces by §4.1 and §4.2 here; the namespace stays the unit of level 1 |
| | §4.3, D280 (early cutoff as a later stage) | done at namespace grain by the digest; at declaration grain by §4.6 |
| check-cache-trust.md | §5, design 3 (`--verify-cache`) | extended to records, §5.4; the three-part contract of §1 there stands, with "the key covers every input" read as "the key and the read list" |
| interface-digest-cache.md | §4 ("within a namespace, nothing changes") | §4.5 |
| | §7 decision 1, stage D (a `?` keeps the digest) | not needed for speed (§4.6); not built |
| | §1.5, stage B (library files) | stage 7 here |
| narrow-cache-stamp.md | §5 (recorded lookups, D3989) | stands; built as row N of the one recorder, in stages 3 and 4, not as its own |
| | §6 and D3990 (a second paper on content) | this note is that paper for project code; for library files, stage 7 |
| | §8 stages 1, 2, 4 | stages 3, 4 and this note |
| cache-namespace-list.md | §4 (D4019) | stands as stage 1; its accessor is row N's |
| declaration-cache.md | §5 (proof records, D4020 to D4022) | stands as stage 2; its key K1 to K5 is §4.4's coarse questions |
| | §4 options B and C, and §9 "not recommended: reusing definitions" | reopened as stage 5 and D4023: C's recorder is built anyway for proofs, and what definitions gain is the cascade above an edit (§2), not their own second |
| | §8 stages 2 and 3 | stages 3, 4 and 8 |
| incremental-recheck.md | §3.4, stage 4b, decision 2 | superseded by records and D4021; stage 4a is stage 8's last item; stages 1 to 3 and 5 there are untouched |
| parallel-checking-stage-3.md | §7 "the proving loop is unchanged" | §4.8; the rest stands |

check-cache-key.md (the compiler part of the key) is untouched.

## 10. Calls, findings, and what I didn't verify

**The orchestrator's calls, as I made them** (each reversible):

- One recorder with two grains, and D3989's and D4019's recorders built as parts of it.
- Interface hashes as the answer for a declaration, not a per-aspect hash (§4.3).
- The read mark in the kernel environment's accessor, behind a measured gate, with the
  id-source fallback (§4.7).
- Statements always checked fresh, through stage 5.
- Shadow counting from stage 3; no separate shadow period for stage 2, which has V1.
- The verify mode as a flag, on Overmind after each cycle; sampling in ordinary runs off.
- Tests are not given records (177 of them take 0.07 s in the probe).
- Where records live (a file each in a folder per namespace, or a pack), how many are kept,
  and the flag's name.
- SW-6321 settled by removing what a failed attempt declared.

**Findings.**

- **F1.** `check --jobs` runs an interface pass for `Aoc.Common` (1.37 s cold, 0.65 s in
  the second run) and then its whole check (0.67 s), though only 16 of its 242 declarations
  are theorems, 0.03 s of proofs **[measured, §2]**. The rule is "any declaration may be
  deferred" (`cache::may_defer`). A pass that can skip 4% of the work is the whole check
  done twice; worth a threshold. This is part of SW-6316's "`Aoc.Common` checked 3× per
  changed run".
- **F2.** Two time functions under `Aoc.Common`'s paths (`Aoc.Common.Frame.%up.time`,
  `Aoc.Common.Coords.turnRight.time`) mention declarations of `Aoc.Common.Proofs`
  **[measured, the hash listing]**: they were made by the first namespace to name them. Row
  M handles it; it is also why a per-namespace view of "who owns this path" can't be taken
  from paths.
- **F3.** `check --verify-cache` (D2802's ticket) isn't in `check --help`. If D2802 was
  answered yes, the ticket was never built; stage 2 builds it.
- **F4.** SW-6327 (a new definition silently hides an `import N (..)` name) is harmless to
  this design, which re-checks the readers of the name. Whether it should warn is still
  open and still worth settling: it changes a theorem's truth without a word.
- **F5.** `stitchwort hash --json --uses` doesn't say whether a mention is in a theorem's
  statement or its proof, which is the one fact needed to predict what an edit re-checks. A
  `statementUses` field would make stage 0's simulation exact.

**Not verified.**

- The recorder's cost, and the kernel accessor's in particular. Nothing was built.
- That every declaration read goes through `Env::def` or `Env::data`: `Def`'s fields are
  private to `crates/core`, where 163 call sites use `.def(` and 21 take the `defs()` slice
  (97 more in `crates/elab`, 52 in the driver) **[measured, grep]**; I read the accessor and
  `body_seen`, not the call sites.
- The list of memo tables is `state/caches.rs` as read; the evaluator's own (`crates/core`'s
  caches, glued values) I did not read. They are keyed by terms, not by session history, as
  far as parallel-checking.md's I-invariants say.
- That a component's write-set can be cut from the journal at declaration boundaries for
  every table (elaborator-state.md §4.8 says the logs index writes by unit; the per-definition
  equation segments do it for one case).
- The simulation's "statement names it" test is a text match on the short name, and its
  graph is term mentions only (§2).
- That the name questions for a namespace's own names can reuse D3989's probe kinds
  unchanged: the level order of `candidates` (`scope.rs:1530`) decides it.
- Read-list sizes, and so validation time and disk.
- The papers in §3 were read through a text proxy; their section numbers are as it gave them.

## 11. Decision for Matt

**D4023: Should definitions, like proofs, be reused one at a time, on the strength of the
list of what each read when it was checked?**

*The problem:* with proofs reused singly (D4020), an edit to a definition still re-checks
every definition in its file and in every file above it, and the proofs there are found or
missed by a blunt rule. In the probe, changing one helper's body re-checked five namespaces
(34 s) when 6 declarations of 1,078 (7 ms) had actually changed meaning (measured).

*The change:* every declaration, not only a proof, is saved with the list of what the
checker looked at while checking it, and is reused when its text and all those answers are
unchanged. For a proof this adds nothing to what you have accepted: the reused proof is
still tested against the freshly checked statement. For a definition there is no such
second test. If the list ever missed something, the definition reused would be the one the
source meant before the edit, and theorems about it would be about that old meaning, until
a check without the cache, or the verify run, showed the difference. Today's cache has the
same exposure for a whole namespace at a time; this would have it per definition, resting on
more recording code.

*What it should do:* an edit to a definition re-checks it and what actually used it: in the
probe a median of 15 declarations and 0.14 s where today it is all 1,078 and 35 s
(estimated from measured figures). Without it (proofs only, definitions always re-checked)
the same edits cost a median of about 1.1 s, because definitions are cheap; so this decision
is worth roughly a second per edit in a library-like file, more in the editor, and is where
the risk above comes in.

*How the risk is held:* the recording is built and switched on for proofs first (stages 3
and 4), where a mistake can only hide a warning inside one proof. From that point every
definition also records its list without using it, and each time a definition is re-checked
anyway the result is compared with what the list would have reused; any difference is
counted. Definitions are switched over only after those counts have stayed at zero on
Overmind's runs over real commits. `--no-cache` and the gates never use any of it.

**[rec: yes as the end state, built last (stage 5) and switched on only after the shadow
counts are clean. Your "I do want you to trust the cache" on 8 Dec may already answer this;
I put it to you because it is the one place where the trust is of a new kind for
definitions.]**
