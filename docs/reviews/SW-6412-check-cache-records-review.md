# SW-6412: soundness review of the check cache's per-component reuse

Fable, 10 Dec 2026. Read-only review of `main` at `ec112aa6e`. Nothing was built or run:
every finding below is from reading the code, and each scenario says so. Not a gate; the
findings are meant to be filed as fix tickets.

Scope: `crates/elab/src/cache/{def_record,proof_record,shadow,mod}.rs`, `reads.rs`, the
component loop in `module.rs`, `crates/driver/src/check_cache.rs`, and commits 566418cc7
(SW-6401), 182413b1a 72c4d9e5d 46328e4aa fbae1da36 (SW-6402), a734833be (SW-6403),
847052005 (SW-6404), 429b29ff3 (SW-6405).

## In short

- **The kernel side holds.** I found no way for a replayed record to make the kernel hold a
  term that names a declaration whose meaning changed: every outside declaration a record
  mentions (in terms and in table rows) is found by path, unique, final, not a stand-in, not
  unfinished, with its recorded interface hash, before anything is admitted. One narrow
  exception in the undo path (finding 5).
- **"Same as a fresh check" does not hold in four places**, all of them reads or writes
  that no key and no read list covers. Two can change results (findings 1 and 7), two give
  wrong lint hints and positions (findings 2, 3, 4).
- **SW-6405's ordering fix is incomplete** (finding 6): a common helper shape is refused on
  every run, so those proofs are still elaborated each time.
- SW-6404 (three namespace entries) is sound: nothing is ever paired across files.

| # | Severity | Finding |
|---|---|---|
| 1 | Wrong result possible | Deriving reads the module's other declarations (its own instances, `T.ext`, index names) with no question recorded, so a data type's record replays after a hand-written instance is added or removed |
| 2 | Diagnostic (wrong lint; destructive if `lint --fix` acts on it) | A record holds only the imports its component was the *first* to use, so replaying it can leave a used import unmarked |
| 3 | Diagnostic | Import marks are kept as absolute positions, and no record key covers where the imports are: a line added above the imports makes every replayed mark miss |
| 4 | Diagnostic | A definition record writes a position in its own file but outside its text as an absolute reference with no hash kept |
| 5 | Unsound in principle, narrow | A proof record refused part way through admission is not fully undone: a statement that already got its body stays final |
| 6 | Robustness (no reuse, `refused` counted) | SW-6405's loop declares helpers out of id order whenever a ready helper follows one that isn't, and then refuses the record, every run |
| 7 | Wrong result possible, contrived | Questions about a file's imports name the file by its index in the namespace, not its name |
| 8 | Diagnostic, in a namespace that already has an error | A component that `collect` already failed (a name taken) can still be replayed from its record |
| 9 | Hardening | A name's answer is only its kind; definition-record replay doesn't check that its new names are free or its paths unused |
| 10 | Robustness | Unit names go into file names unescaped; eviction is by write time |

## Findings

### 1. Deriving reads the module's other declarations, unrecorded (wrong result possible)

`derive_show.rs:626` `item_declares_instance` answers "does this module declare its own
instance of `interface` for this type?" by looping over `self.unit.module.items`. It is
called from `declares_instance_of` / `declares_instance_for` / `has_written_instance`, and
so from `derive.rs:313` (`group_and_own`), `derive_ord.rs:126,128`, `derive_finite.rs:104`
and the Show derive. `derive_ext.rs:92` `declares_ext` and `derive_index.rs:141`
`declares_index_name` do the same by item name. None of them notes a read (there is no
`reads::` call in any `derive*.rs`). The items they look at are other components, usually
*later* ones, so nothing about them is in the data type's text key, its dependency names
(`instance_edges` adds edges only to `Kind::Def` and `Kind::Test` items, `module.rs:2817`),
its read list, or the coarse question (which covers what was checked *before*).

So a data type's definition record is found and replayed when the only change is that the
module gained or lost a hand-written instance for it.

Scenario A (not run):

```
namespace P.A

data Colour = Red | Green

def same (a: Colour) (b: Colour): Bool := a == b
```

1. `check` (cold). `Colour`'s record holds the derived `DecEq`, `Ord`, `Show` instances.
2. Append `instance DecEq Colour := …` (hand-written).
3. `check` (warm). `Colour`'s text, dependency names and every answer are unchanged, so its
   record replays and the derived `DecEq Colour` row is back. The new instance is then
   elaborated and hits `interfaces.rs:807`: `E-INSTANCE-OVERLAP: DecEq Colour already has an
   instance`. `check --no-cache` derives no `DecEq` and accepts the file.

Scenario B, the other way round, is quieter: start with `data T` plus a hand-written
`instance Show T`, check, delete the instance. `T`'s record (no derived `Show`) replays, and
a later `x.toText` reports no `Show T` instance where a fresh check derives one. The
`T.ext` and index-name variants replay derived names over the user's own declaration of the
same key (replay inserts names without looking, finding 9).

`--verify-cache` does see this (it elaborates and compares), but only if it is run after
such an edit.

Same class, diagnostic only: `W-CTOR-HIDES` reads `module.referenced` (every name the
module's text writes, `lib.rs:3380`), so a data type's replayed record keeps or lacks that
warning after another declaration starts or stops writing the hidden constructor.

**Smallest fix.** Record a question in the three accessors, answerable before the component
starts because it is syntax: `Ask::OwnInstance(interface path, item name)` and
`Ask::Declares(item name)`, answered with the same predicates in `shadow_answer`. Bump
`SHADOW_FORMAT`. (A scan would not do: the coarse answer doesn't cover later items.) Add
the two scenarios as tests in `def_records.rs`, and a source-level test that
`module.items` is not iterated outside `module.rs` without a note.

### 2. A record holds only the imports its component was first to use (diagnostic)

`def_record.rs:563-571` and the same lines in `encode_proof_record` write the import items
in `scope.used_imports()` *less* those already marked when the component started
(`pending.used_imports`). Under the stage 2 blunt key that was right: the key covered
everything checked before. Under read lists (SW-6401, SW-6402) nothing ties the record to
"an earlier component had already marked this import".

Scenario (not run):

```
namespace P.A
import Std (Option)

def a (x: Option Nat): Nat := 0
def b (x: Option Nat): Nat := 1
```

1. `check` (cold). `a`'s record lists `Option`; `b`'s lists nothing (already marked).
2. Change `a` to `def a (x: Nat): Nat := 0`.
3. `check` (warm): `a` is elaborated and doesn't use `Option`; `b` is replayed and marks
   nothing. `unused_imports` (`lint_unused_import.rs:61`) reports "`Option` is imported but
   not used". `--no-cache` doesn't. The hint is then stored in the namespace's entry.

`lint` takes the same cache flags as `check`; I did not trace whether `lint --fix` can act
on a hint that came from a replay. If it can, it removes an import that is in use.

**Smallest fix.** Give each component its own complete set: empty `used_imports` at the
component's start and union the earlier set back at its end (as `Scope::without_noting`
does), and write the whole set. Bump both record formats.

### 3. Import marks are absolute positions that no key covers (diagnostic)

The marks are written as (file index, start, end) and replayed with
`scope.note_import_used(span)`. `def_record.rs:560` says "Where the imports are is in the
namespace's key", but a record isn't found by the namespace's key: its own key holds the
component's text only, and the import questions' answers leave positions out
(`scope.rs:733` `keyed` drops the span). The proof records' old cover for this
(`proof_prefix` hashes the imports with their spans, `module.rs:472`) is now reached only
through the coarse question.

Scenario (not run): the file above, checked cold; add a comment line above `import Std
(Option)`; check warm. Both definitions replay and mark the old position, which is no
import item now, so `Option` is reported unused. An import reordered so that an old
position lands on another item marks the wrong one and hides a real unused import.

**Smallest fix**, with finding 2: write each mark as (file name, local name, key) and at
replay mark whatever span the file's import tables now register for it
(`scope.imports` / `qualifiers` hold `(key, span)` per local name); a mark that finds no
item is a miss.

### 4. Own-file positions outside the component have no hash (diagnostic)

SW-6403 lets a record write a position outside its text as a reference to "a file the
record names". `Out::place` (`mod.rs:2342`) accepts any file in `namespace_file_names()`,
which is every library file and every project source file, the component's own included.
`encode_stamped` (`mod.rs:3452`) then leaves `unit.own_files` out of the hashed table, as is
right for a namespace entry (its key covers its text) and wrong for a record (its key
covers only the component's text). `def_record.rs:708` checks only the hashed table.

So a definition record that holds a position elsewhere in its own namespace's files (the
case the doc calls "a time function or a helper placed elsewhere", or a type declared in
the same file, as SW-6405's `Plane.sw` case was across files) replays that position
unchanged after the file is edited above it. The position is then wrong in labels and in
the namespace entry written afterwards. `--verify-cache` would report such a record as
stale (the bytes differ).

Positions are not used for meaning anywhere I looked (scope entries' spans feed only
labels: `scope.rs:2172`, `2700`, `2749`, `2780`); the one semantic use of a span is the
import marks above.

Proof records are sound here but coarse: `encode_proof_record` hashes every file in its
table, own file included, so a proof holding such a position misses on any edit to its file.

**Smallest fix.** In `encode_stamped`, skip own files only when `unit.record` is `None`.
Better, later: write an own-file position as an offset from the declaration it lies in.

### 5. A refused proof record can leave a statement final (unsound in principle, narrow)

`replay_proof_record` takes `self.kernel.mark()` after the statements are declared, and on a
refusal calls `forget_since(&mark)`, which removes declarations made since the mark and, by
its own doc (`globals.rs:951`), changes nothing older. But `admit_proof_record` gives a
statement (older than the mark) its body through `admit_trusted_group`. If a later step in
the same loop then refuses, the helpers are removed, the statement stays final with a body
that names removed ids, and the caller goes on to "elaborate the proof" of a theorem the
kernel already holds as proved. If that elaboration failed, the theorem would still be
final and not a stand-in.

Reachability: the statement's group is admitted only once every helper its body names is
done, so a later refusal needs a helper the final proof doesn't reach (one left by a
discarded attempt, if those can be final), or a cancellation between kernel calls
(`kernel_op` starts a budget each time). I could not show either happens in a plain
`check`, and the fresh elaboration would normally succeed, so I rate this narrow. The doc
comment "On any problem, nothing has changed" is not true as written. Definition records
don't have this: everything they admit is newer than their mark.

**Smallest fix.** Work the order out first, with no kernel calls (the loop's `declared` /
`done` bookkeeping is pure), refuse there if it can't be ordered or the ids wouldn't match,
then admit, statements' groups last.

### 6. SW-6405's order loop still refuses a common shape (robustness)

`admit_proof_record`'s declaration loop skips a helper whose type names a helper not yet
done (`continue`) and goes on to the next. `admit_trusted_def` gives the next free id, so
the helper after it gets the skipped one's id, and `id.0 != base + k` returns "a helper
declared out of order". With helpers `h1`, `h2` (type names `h1`), `h3`: pass one declares
`h1`, skips `h2`, declares `h3` at `h2`'s id, and the record is refused. The undo is clean
here (no group has been admitted yet), but it happens on every run: the proof is elaborated
each time, the same record is written again, and `refused` ("never expected") counts it.
The test added with SW-6405 has two helpers, where the skipped one is last.

**Smallest fix.** `break` instead of `continue` when a helper isn't ready, so helpers are
always declared in id order; add a three-helper test.

### 7. Import questions name a file by index (wrong result possible, contrived)

`Ask::Import`, `Wildcard`, `Renamed`, `ImportTable`, `Extenders` and `Aliases` carry the
file's index in `module.files` (sorted by name), and so do the records' import marks. The
text key holds the file's *name*. In a namespace of several files, adding or removing a
file that sorts earlier shifts the indices, and the list is asked about another file.

Scenario (not run): namespace `P.A` in `m.sw` and `z.sw`, both with `import P.X (helper)`;
`f` in `z.sw` calls `helper`. Check. Then add `a.sw` to the namespace and change `z.sw`'s
import to `import P.Y (helper)`. `f`'s list asks `Import(1, "helper")`, now `m.sw`'s, and
gets the old answer; `f` replays calling `P.X.helper`.

**Smallest fix.** Carry the file's name in these questions (or put the file's index in the
text key, at the cost of a miss for every later file when one is added).

### 8. A component `collect` failed can be replayed (diagnostic)

`check_component` returns at once for a component whose item already failed (`module.rs`,
"Already reported (a constructor or operation name taken)"), but `shadow_start` and
`def_record_start` run before it and don't look. If the only change is a new declaration
above that takes one of its constructor's names, the own name's answer is still "an
unchecked name" (finding 9), the list can hold, and the record's declarations are admitted
for an item whose status then stays failed. The namespace has an error either way, but the
warm session holds a type a fresh one doesn't, so the errors after it differ.

**Smallest fix.** In the module loop, skip both starts when any member's status is failed.

### 9. Two cheap checks that would turn several of the above into misses (hardening)

- `Scope::answer` for `Ask::Key` hashes only the kind of what the key names
  (`mem::discriminant`), not what it names. `shadow_fingerprint` already adds
  `stored_path` for the same reason. I didn't find a key that can be re-pointed at another
  declaration of the same kind while the old one survives, but `Unchecked(item)` is one
  kind for every item. Adding the target's path (or the item's name) costs nothing.
- `read_def_record` doesn't check that the record's new names are free, or that its
  changed names are this component's own unchecked ones, or that none of its own paths is
  taken; `read_proof_record` does check the names (`"… is in scope already"`), and
  `decode` checks paths only for time functions.

### 10. Store (robustness)

- A unit name goes into the file name as it is (`check_cache.rs:143`). A definition or
  read-list unit ends in the item's name, and a test's is `test "<label>"`: a label with a
  `/` makes a path into a folder that doesn't exist, the rename fails, and the record is
  never stored though `def_written` counts it. A long label passes the file-name limit the
  same way. A label containing `-` can make one unit's prefix match another's files in
  `evict`. Fix: escape or hash the unit in `file()`.
- Eviction keeps the newest three by write time. Replaying an entry doesn't touch it, so
  the entry an undo just used can be the one the next edit evicts. Only a miss.

## What I checked and found sound

**Q1, keys and neighbours.**
- A read list is looked up by the component's text alone and asked against the session as
  it stands before the component; a record is filed under the hash of the whole list
  (questions, answers, fingerprint), so a record can't be reached through a list whose
  answers don't all hold.
- The per-component generation (fbae1da36): `unit_changed()` runs before `shadow_start` and
  `def_record_start` take their log positions, so every key the component writes is logged
  after them whatever earlier components wrote or rolled back. A nested unit or a library
  file loaded part way makes the definition record unwritable (`segments`,
  `library_loaded`); the namespace's own check (`units_from … != capture.unit`) is not
  disturbed, since the new segments are the same unit's.
- Answers worked out at the end of a component (declarations, rows) can only cause a miss
  when the component changed them itself, never a wrong hit.
- Instances: keyed searches are answered as before the component; rows for the component's
  own types are left off, correctly. Namespace-list questions are on the list
  (`Ask::Project`), checked again at replay (`answers_unchanged`) and noted again for the
  namespace's entry. Included files likewise (`Ask::File`, `files_unchanged`, the include
  trace). Library files load before the first component; a time function made on demand
  gets one answer made or not, a record that *holds* one already made is refused
  (`decode`, "is made already"), and one that *needs* one not made misses on V2.
- What replay skips of `check_component` and a later component could read: the six
  `guards`, `def_items`, import marks, includes, questions are handled (import marks
  wrongly, findings 2 and 3); `session.walks` / `facts` / `expansions` are only filled when
  the cache is off (`main.rs:3265`); unit-level warnings are drained into the component's
  diagnostics and so are in the record.
- Abilities, defaults, extensions, `auto`: I read the answer functions and the memo rule
  (`note_memo_hit`) and found nothing wrong, but did not audit every reader; the SW-6353
  review and `--verify-cache` are what hold those.

**Q2, trusted admission.** Still checked at a hit: checksum, key, salt, build
(`exact_hit`); declaration counts; every dependency by path, unique, with its interface
hash (`decode`, which covers table rows too, since every reference is written through
`Out::def` / `Out::data`), then final, not an assumption, not unfinished; references in
range; built-ins refused; the kernel's structural checks. Trusted: the terms' types,
termination, positivity, universes, the recorded hashes, the table rows and marks as
written. The interface hash covers the opaque mark and unfolding lists (`hash.rs:876`), so
V2 alone is enough for the kernel's verdict; I found no stale-dependency path.

**Q3.** Above (finding 4): positions are diagnostic except import marks. The hashed table
is complete for proof records and for other namespaces' and library files in definition
records; own files are the gap.

**Q4.** Every read in `check_cache.rs` is by (unit, key). A namespace entry carries its own
digest, questions and library keys inside its seal; a record is filed under its list's
hash; up to three lists live in one file under the text key. Keeping three entries changes
only which keys are still on disk. No cross-pairing is possible.

**Q5.** Definition records: `admit_replayed` undoes everything since a mark taken before
its first call, truncates owners and paths, and nothing else has been touched yet; the
steps after it can't fail. Proof records: finding 5.

## Not checked

- Each §4.3 accessor one by one, `Tables::replay` / `TablesDelta` contents, and the
  kernel's `admit_trusted_*` bodies.
- `--jobs` workers, the editor's `GatedCache` and the playground's `LayeredStore` (records
  are off under navigation; I didn't confirm the playground's setting).
- Whether a later component can rewrite a name an earlier one added, which with a
  generation per component would list that name as both new and changed in the
  namespace's entry (`namespace_parts` doesn't dedup; `encode_def_record` does).

## Doc corrections

- `def_record.rs:560` and the matching proof-record comment: "Where the imports are is in
  the (namespace's) key" is no longer true of either record.
- `proof_record.rs`, `replay_proof_record`: "On any problem, nothing has changed" (finding 5).
- `def_record.rs` module doc and `check-cache.md` say a position may be "in a file the
  record names (a library file … or one it included)"; the code accepts any project file.
- `cache-end-state.md` §5.2 says elaborating a declaration depends on its text and its
  reads; the module's item list is a third input (finding 1) and belongs in §4.3 as a row.
