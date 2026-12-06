# A narrower stamp for the check cache (SW-6150)

**Status:** design note, 6 December 2026, Fable paper lane, for Matt's decisions (D3989,
D3990, at the [end](#10-decisions-for-matt)). Commissioned by D3978. Nothing is built.
Marks: **[read]** read in the code (file:line, at `bbcd7b5ca`); **[measured]** measured
today with main's release binary (§2.5) or by a named source; **[estimated]** my reasoning;
**[recalled]** a fact about another system from memory, not looked up today.

It builds on [importer-needs.md](importer-needs.md) (§4 and §9 there asked this question),
[check-cache-trust.md](check-cache-trust.md) (the rule a key must obey),
[check-cache-across-updates.md](check-cache-across-updates.md) (carried-over entries) and
[interface-digest-cache.md](interface-digest-cache.md) (digests; its stage B for library
files is designed but not built), and doesn't repeat them.

## 1. In short

**The problem.** Every cache entry (each std file, the core, each project namespace) is
stamped with one hash of *every name in the standard library*. Add one name anywhere in std
and every entry in every project misses. 126 of last week's 159 std commits added a name
**[measured, importer-needs §9]**. Matt's model is the right one: "an edit to a standard
definition would invalidate only the cached definitions that depend on that definition. So a
brand new unused function, for example, would not slow anything down."

**Why the stamp is there.** A new name can change what existing code means *without that
code mentioning it*: it can make a short name ambiguous, take over a dot call, hide an
extension. The entry's key doesn't see that, so the stamp covers it, as bluntly as possible.

**The change.** Each entry records the **name lookups its elaboration made** in the library's
name table ("is there a `Std.List.foo`?", "which constructors are called `Leaf`?"), with a
hash of the answers. An entry is good when its key matches, as now, and every recorded lookup
gives the same answer against today's library. A new name then misses exactly the entries
that asked a question whose answer it changes. Any lookup the recorder can't describe
precisely counts as "depends on every name", which is today's behaviour, so an unclassified
case costs speed, never correctness (§5.2).

**What it should do** (a one-line program importing `List` and `Nat`, 18 cache entries;
§2.5):

| Matt's case | today | after this note | after the second half (§6) |
|---|---|---|---|
| a new unused function in a std file the program doesn't load | all 18 entries miss, 1.28 s **[measured]** | none miss, about 0.07 s **[estimated**: the warm time; a run that ignores the stamp misses only the core, **measured]** | the same |
| a new unused function in a file it does load (`List/Toolkit.sw`) | all 18 miss, 1.33 s **[measured]** | that file and the 4 files that need it; the other 13 hit; about 0.35 s **[estimated from a measured 0.78 s run that also re-did the core]** | that file only |
| an edit to one definition's body | that file and every file and namespace that reaches it | the same: no name changed, the stamp never missed | only what uses that definition |
| a changed statement | as the row above | the same | only what uses that statement; and nothing above those unless *their* statements change |

So this note delivers Matt's model for **names**. The other half of the model, **content**
(rows two to four's last column), is a separate fact about today's cache: a key covers the
*text* of every file an entry can reach, so any edit to a file re-checks everything above it,
used or not. Narrowing the stamp is needed first (while the stamp misses everything, nothing
finer can show), and is sound alone. The content half is sketched in §6 and is D3990.

**Why carry-over doesn't already do this** (§2.4): it does skip the stamp, but by not
checking it. It is the labelled "may be stale" mode: off by default in the CLI, never used by
the gates, never used for the core, and a session that carried anything over writes no exact
entries. This note makes the same hits *exact*, by checking what carry-over skips.

## 2. What an entry depends on today

### 2.1 Key, stamp and dependency list [read]

| part | what it covers | where |
|---|---|---|
| **key** of a std file | format, modes, its path and text, and the keys of the files it needs (`edges`), so the text of everything it can reach | `library_keys`, `cache/mod.rs:922-966` |
| **key** of a namespace | format, modes, its sources, and for each namespace below it the interface digest (or text key) and its exported names | `namespace_cache_key`, `:1350-1426` |
| **library list** in a namespace's entry | the std files its needs name, and its dependencies' reach, each with its key; compared before an exact replay | `namespace_parts` `:1870-1884`, `library_unchanged` `:1254-1268` |
| **dependency list** in every entry | every outside declaration its terms mention, by path and content hash; replay refuses a mismatch | `Dep`, `:116-118`; importer-needs §2 item 4 |
| **stamp** | the build, its kernel side, whether exact, and one digest: the core's digest plus **every std file's path and every name's key, kind and three flags** | `Stamp` `:443-457`, `library_interface_of` `:2757-2781`, tested in `usable` `:756-767` |

The stamp test is shared by all four kinds of entry: std files, namespaces
(`replay_namespace`), generated equations (`cache/equations_entry.rs:271`) and the core
(check-cache-trust.md, "Added for the core's entry"). So one new std name also colds every
project's namespaces: `tools/fmt` is 428 s cold against 2.6 s warm **[measured,
check-cache-across-updates §1]**.

### 2.2 Why names need covering at all [read]

Lazy loading rests on one rule: "a program resolves and elaborates exactly as if every file
were loaded" (`library.rs:6-15`). It holds because every std name, loaded or not, is in the
one name table (`install_library`, `library.rs:1093-1110`), and resolution, imports,
ambiguity and dot notation all read that table. So the table is an input to every unit's
elaboration, and it is built from the *whole* library, including files the unit never loads.

### 2.3 What the keys already cover, and what they don't [read]

**Covered by keys: everything a unit loads.** A std file's key covers the text of its whole
edge closure, and the edge *list* itself (a new edge is a new part in the hash). The edges
come from resolving every reference the file makes (`library.rs:278-328`), dot calls
included (`:343-381`). So if a new name makes an existing reference in a std file resolve to
a different file, that file's key changes. Content is over-covered, if anything: §6.

**Not covered by keys: lookups that leave no edge.** These are what the stamp is for.

- *Negative answers.* "There is no `Std.x`", "only one thing is called `x` at this level",
  "`Alias.f` doesn't exist, so try `List.f`". A new name flips these. An ambiguous name
  makes no edge (`note_library_use` only notes `Resolved::Found`, `library.rs:1270-1287`),
  so a newly ambiguous name changes no key.
- *Positive answers about names that are never loaded.* A doc link `[Std.Foo.bar]` is checked
  against the table (`doc_links.rs:232-245`) and makes no edge; the `function` flag of an
  unloaded name decides a `W-LAMBDA-SHADOW` warning (`check.rs:11368`,
  `library.rs:1081-1091`). Removing or changing such a name changes the result.
- *Everything in a project namespace.* A namespace's key doesn't include its std needs; its
  entry stores the needs (`PreOut`, `cache/mod.rs:1863-1869`) and replays them. If a new std
  name would change what a reference resolves to, the stored needs are stale and nothing but
  the stamp notices. Two details: a dot call's field is stored only if some std function has
  that name *when the entry is written* (`library.rs:1289-1293`), and the library list is
  compared file by file, so a file the namespace would *now* need isn't looked at.

So the brief's question, "may today's keys already cover it?", has the answer: for content,
yes; for names, only where a lookup became a load.

### 2.4 Why carry-over doesn't avoid these cold starts [read, measured]

With carrying over on, `usable` accepts an entry whose stamp fails the exact test as a
*carried-over* hit, provided the kernel side matches (`cache/mod.rs:768-777`); for a
namespace it even skips the library list and relies on the dependency list's hashes alone
(`:1931-1936`). So it does turn these misses into hits **[measured: §2.5, 17 of 18]**. It
isn't the answer because:

1. **It skips the question instead of answering it.** A carried entry was elaborated against
   another name table, and nothing checks whether a new name changed what the source means.
   That is its documented price: it can hide "a new std name that makes a short name resolve
   elsewhere" (check-cache-across-updates §5). Hence the label, and hence:
2. **It is off where it would be trusted.** The CLI is exact by default; the verifier, the
   tiers and Overmind never carry over (§6 there). It is on in the editor and by request.
3. **It doesn't heal.** A session that carried anything over writes only non-exact entries
   (`carried_anything`, `:750-752`; `encode_stamped`, `:3145`), so the next plain `check` is as cold
   as before.
4. **The core is never carried** (exact only), and the core alone is about a third of the
   cold second **[measured: 0.50 s with only the core missing, against 0.07 s warm]**.

Put the other way round: a carried-over hit is an exact hit *minus the checks this note
adds*. The design below is what makes carry-over's speed honest for std changes; carry-over
keeps its real job, compiler rebuilds.

### 2.5 Measurement [measured]

Main's release binary (`a850c4dd3`), `STITCHWORT_JOBS=2`, a scratch copy of this worktree's
std and a scratch cache; `P1.sw` is `import Std (List, Nat)` and `def main: Nat := [1, 2,
3].length`. The cache holds 18 entries (the core and 17 std files), 2.0 MB.

| std | plain `check` | `check --carry-over` |
|---|---|---|
| unchanged (warm) | 18 hit, 0.07 s | |
| unchanged (cold fill) | 18 miss, 1.37 s | |
| plus `def Float.Model.sw6150Probe` (a file P1 doesn't load) | 18 miss, 1.28 s | 17 carried, 1 miss (the core), 0.50 s |
| plus `def List.sw6150Probe` in `List/Toolkit.sw` | 18 miss, 1.33 s | 12 carried, 6 miss (the core, Toolkit, `List/Append`, `Count`, `Map`, `Text/Basics`), 0.78 s |

The carry-over column is the oracle for this design: a carried std file is one whose key
didn't change, which is what a recorded-lookups hit would be if none of its lookups changed.

## 3. Every way a name can change a result

A name can be **added**, **removed**, **moved** to another file, or **changed** in kind or
flags. An entry is only written for a unit without errors (D284), so "before" is always a
successful elaboration. Each row is a reader of the name table, what a change does to an
existing unit, and what the unit must record. The probe kinds are defined in §5.1.

| # | reader [read] | how a name change alters an existing unit | record |
|---|---|---|---|
| 1 | Short name at the unit's own level: a std file sees `Std.x` at its root first (`candidates`, `scope.rs:1547-1568`) | a new `Std.x` takes over from the import that used to supply `x`: a different meaning, silently | `Key(Std.x)`, absent |
| 2 | Imports by name, `import Std.List (map)` (`add_imports`, `scope.rs:2948`) | removed: import error; changed kind: different reading | `Key` of each item, `Namespace` of the path |
| 3 | `import Std.K (..)`: the table is built from every key under `Std.K.` (`wildcard_source`, `scope.rs:3354-3371`) | a new `Std.K.x` makes a used `x` ambiguous with another `(..)` import (`E-AMBIGUOUS` at the use), or beats the default-level meaning of `x` | per short name looked up that reaches this level, `Key(Std.K.x)` for each `(..)` namespace: *not* the whole member list |
| 4 | Default names (`PRELUDE` and `std_root`, `scope.rs:1623-1645`) | a root name added or removed | `Key(Std.x)` |
| 5 | Constructors and operations by short name, wherever their type is visible (`followers`, `scope.rs:1537-1544` and each level) | a new constructor or operation called `x`: ambiguity, or a new meaning | `Followers(x)` |
| 6 | Qualified names `A.b.c` (`resolve_any`, `scope.rs:1302-1425`; `qualifier`, `:281-345`) | a new namespace `Std.A` makes `A` a library qualifier, or ambiguous with an imported one; a new longer prefix `Std.A.b` turns a field access into a declaration; a prelude type's member set changes (`members_only`) | `Namespace(Std.A)`, `Key` of each prefix tried |
| 7 | A constructor as a dot receiver, `Red.f` (`scope.rs:1341-1364`) | a new member `Color.f` | `Key` |
| 8 | Dot lookup through the type's view: each head's namespace in turn, alias first, then what it unfolds to; first namespace with `f` wins (`find_in_view`, `dot.rs:1218-1260`) | a new `Alias.f` takes over from `List.f`; a new `Std.List.f` takes over from a project extension `T.f` (the table is asked before `visible_extension`, `dot.rs:1238-1250`) or from the alias fallback | `Key(ns.f)` for each head tried, found or not |
| 9 | Alias fallback, D3941: a scan of every key for alias functions called `f` (`alias_fits`, `dot.rs:1645-1737`); off inside std (`:1651`) | a second visible alias with `f`: `E-AMBIGUOUS`, or "own namespace wins" changes the choice | `Short(f)` |
| 10 | Names the compiler looks up itself: `Std.List.<method>` for comprehensions (`dot.rs:586-607`), `NonEmptyList.toList` (`:610-625`), `Function.update` (`:1195`), congruence lemmas `FCong…` (`congruence.rs:102-107`, `:275`, `:702`), equations `f.eq2`, `arithmetic`'s and the guard lemmas' names, the interface methods behind `∈`, `⊆` and `ToList` (D3960) | present or absent decides how the construct is translated | `Key` |
| 11 | The needs pre-pass (`note_library_use`, `library.rs:1232-1294`): which files a unit loads | a reference resolves to another file; a dot field gains a target in reach (`resolve_needs`, `:410-437`); so a different set is loaded and `auto` has a different reach | the same `Key` probes, plus the reach check of §5.3 |
| 12 | Flags of names that aren't loaded: `function` (`W-LAMBDA-SHADOW`, `check.rs:11368`), `kind` (`data_namespace`, `library.rs:1339-1349`; operations aren't default names, `scope.rs:1634-1641`), `follower`, `candidate` (dropped after its file loads if unconfirmed, `library.rs:1866-1868`) | a warning appears or goes; a name resolves as another kind | the `Key` answer includes kind, the three flags and the owning file |
| 13 | Doc links (`doc_links.rs:232-245`; the core's against the whole index, `core_link_names`) | a removed target is a broken link, which fails a std file | `Key`, `Namespace`; the nearest-name scan (`:147`) is `Whole` until made lazy |
| 14 | Unloaded files' *signatures*, read to type a dot chain (`receiver_namespace`, `library.rs:1305-1334`) | a changed result type changes the needs | `File(path)`: that file's key |
| 15 | Warnings kept in entries whose text or presence reads names: `L-UNUSED-IMPORT` (every lookup marks its import, `scope.rs:160-166`), `L-IMPORT-TWICE` (`:3303-3315`), hiding notes (`:2063`) | follow from the lookups above | nothing more, if they read through the same accessors |
| 16 | Suggestions and near misses in *errors* (`scope.rs:2190`, `:2579`, `:2753-2779`; `dot.rs:1895`, `:2064-2160`) | none on an entry: a unit with an error is never written (SW-4824's argument for leaving `accessor` and spans out of today's stamp). But an error built speculatively and thrown away (`find_quietly`, `prefix_form`) still runs its scan | `Whole` when a scan runs; a precision matter (stage 2), not soundness |

**Not name-table readers, and already covered by keys** (checked because the brief lists
them):

- **Instance search** reads a table keyed by interface and type, filled as files load. The
  index refuses a library instance that isn't in its type's or its interface's file
  (`instances_beside`, `library.rs:718-775`), so wherever it can be asked for, its file is in
  the asker's closure and in its key. A new instance is a text change to a file the asker
  reaches. (Finding F2: the rule skips instances whose interface or type isn't a data type.)
- **`auto`'s reach** is the closure of the unit's needs (`library.rs:1373-1393`), and its
  candidates are filtered by it (`auto.rs:1400-1404`, `:1474-1478`); there are no library
  decision procedures (D58, `library.rs:1143-1146`). So `auto` reads content in reach, which
  keys cover, and the reach itself, which is row 11.
- **Operators that find instances** are instance search once the method is named (row 10).
- **Navigation** stored in `+nav` entries records what the lookups found.
- **Whole-index conditions** (a duplicate name, a misplaced congruence lemma or instance, a
  cycle) stop the index being built at all.

That is the list I could find by reading every caller of the table's accessors and of
`LibraryIndex`'s (`scope.keys`, `rows`, `entry`, `get`, `has`, `is_namespace`,
`followers_named`, `default_candidates`, `owner`, `names`, `dot_targets`, `candidates`,
`body_role`, `explicit_arity`, `is_accessor`, `pending_is_function`). The design doesn't rest
on the list being complete: see "fail closed", §5.2.

## 4. Options

| option | a new unused `Std.List.foo` misses | entry size, check time | complexity | how it fails |
|---|---|---|---|---|
| **A. Today:** one digest of every name | everything, everywhere | 32 bytes; one hash per session | none | can't: it is the safe extreme |
| **B. Drop the stamp, trust keys** | only what the text change reaches | none | none | **unsound**: every case in §2.3's second list is a silent stale hit. Rejected |
| **C. Per-namespace name digests:** an entry lists the namespaces it can see, each with a digest of that namespace's names | every entry that can see `Std.List`: nearly all of them, since most std commits add to `List`, `Nat`, `Map` | a few hundred bytes; a digest per namespace per session | medium: "can see" has to include every type a dot call might land on and every type whose constructors are in scope, which isn't known from the source, so it needs the same recording as E | a namespace wrongly left out of "can see" is a stale hit; and it doesn't meet Matt's test (an unused function in a popular namespace still colds everything) |
| **D. Per-short-name digests:** an entry lists the last components it asked about (`foo`, `size`), each answered by every name ending in it | entries that mention any `foo` | a few KB; a hash lookup per name | the same recording as E, coarser answers | sound if recording is complete; a new function with a common name (`size`, `map`, `toList`) still misses widely |
| **E. Lookup records (recommended):** the lookups made, by kind, with their answers | only entries that asked about `Std.List.foo`, a constructor called `foo`, or made a scan | 5-10 KB an entry beside a 100 KB average **[estimated; entries measured at 2.5-582 KB]**; some hundreds of hash lookups per entry, well under a millisecond a run **[estimated]** | recording in about a dozen accessors; validation in one place | a lookup that bypasses the recorder is a stale hit: closed off by construction and by the nets in §5.2 and §7 |
| **F. Per-class instance digests** (the brief's suggestion) | n/a | | | not needed: instances aren't found through the name table, and the files that can hold one are already in the key (§3) |
| **G. Re-resolve on load:** keep no record; re-run the needs pre-pass and compare | as E for syntactic references | none stored; a parse and a resolve pass per entry per run | medium | misses everything decided during type checking (rows 7 to 10), and costs a parse the index cache exists to avoid. Rejected |

E is C and D with the granularity turned up, at the same engineering cost, since all three
need the recorder. D's answer function is kept inside E for the lookups that really are by
short name (rows 5 and 9). GHC's recompilation check works the same way: an interface file
records, per imported module, the names used with their fingerprints and a hash of the export
list for the cases where a new name could matter **[recalled]**; build-system papers call it
a verifying trace **[recalled]**.

## 5. The design: recorded lookups

### 5.1 Probes and answers

A **probe** is a question put to the library's name table; its **answer** is computed from
the static index (`LibraryIndex`), never from what happens to be loaded.

| probe | answer |
|---|---|
| `Key(K)`, `K` under `Std.` | absent, or: kind, `follower`, `function`, `candidate`, and the path of the file that declares it (so a move counts). `accessor` and the span stay out, as today (SW-4824) |
| `Namespace(P)` | whether any key lies under `P.` |
| `Followers(x)` | the keys of the constructors and operations whose short name is `x`, sorted |
| `Short(x)` | every key whose last component is `x`, with its `Key` answer, sorted |
| `File(path)` | that std file's key (its text and what it needs) |
| `Whole` | today's digest of every name |

An entry's sealed header gains the sorted list of probes and one hash over their answers. The
stamp keeps the core's digest as a field of its own (every unit depends on all of the core),
and keeps the whole-index digest, now only as a shortcut (equal means no probe needs
asking) and for statistics.

Project names need no probes: a namespace's key covers its sources, the project's namespace
list and, for each namespace below it, a digest and its exported names (§2.1).

### 5.2 Recording, and failing closed

- **Where.** The table's fields are private to `scope.rs` and read through about ten
  accessors; `used_imports` already records every lookup's import there
  (`scope.rs:160-166`), so the pattern exists. Each accessor notes its probe in the recorder
  of the unit being elaborated. `LibraryIndex`'s reads (`owner`, `dot_targets`, `names`,
  `files[f].names`, `module()` of an unloaded file) go through a view that does the same.
- **Units.** One recorder per cached unit, stacked the way units already nest
  (`enter_nested_unit`, `library.rs:1835`): a std file loaded in the middle of a namespace
  records into its own. The needs pre-pass of a namespace records into the namespace's. The
  core and generated equations are units too.
- **Fail closed.** A read that an accessor can't describe as one of the precise probes
  records `Whole`. So the first build can classify only `Key`, `Namespace` and `Followers`
  and still be sound; each later refinement (the per-lookup wildcard rule, `Short` for the
  alias scan, lazy error notes) only removes a `Whole`. A test asserts no std entry holds
  `Whole` once stage 2 is done.
- **No way round.** A source-level test fails the build if the table's fields or the index's
  name lists are read outside the allow-listed accessor modules.
- **Shadow mode first.** Stage 1 records and validates but still misses whenever the
  whole-index digest differs, as today. On each such miss it knows what it *would* have done;
  if it would have hit, the fresh elaboration that follows is compared with the stored entry.
  A difference is a recorder bug, counted (`Stats`) and reported. This costs nothing (the
  miss was happening anyway) and turns every std commit in the daily loop, about 18 a day,
  into a test over every entry in use. The switch to real hits (stage 2) is then one line.

### 5.3 Validating

An entry is an **exact hit** when: the stamp's build and exact flag are right (as now); the
core's digest matches; and either the whole-index digest matches or the probes' answers,
recomputed against the session's index, hash to the stored value. For a namespace, also:

- its library list is compared as now (keys of the files it reaches), and
- its **reach is recomputed from its stored needs** against today's index
  (`resolve_needs`, then the closure) and must be the same set of files as stored. This is
  what catches a dot field that gained a target in a file the namespace can reach (row 11)
  without missing when `Graph.map` is added and the namespace never reaches `Graph`. For it
  to work, the pre-pass stores every unresolved dot field, not only those with a target
  today (§2.3).

Validation reads the index only, so it runs before anything loads: a plain `check` that
leaves a namespace out (`plan_entry`) can use it unchanged.

### 5.4 Why a hit can't be stale

> **Claim.** If an entry's key and core digest match and every recorded probe has the same
> answer, elaborating the unit now produces that entry.

Elaboration is a deterministic function of the unit's text and modes (the key), the content
it reads from what it loads, and the answers to its name lookups. Follow the two
elaborations side by side: they make the same first lookup; it is recorded, so it has the
same answer; so they continue the same way to the next. By induction every lookup is one of
the recorded ones with the recorded answer, and the result is the same. Recording answers
for lookups that were *not* decisive only costs precision. It rests on:

- **A1. Content is covered by keys.** Unchanged, and today's argument (§2.3).
- **A2. Load-independence.** What the live table says about a std name is a function of the
  index's answer and of which files the unit's needs load, not of session history. This is
  the existing rule of `library.rs:6-28` (T2 in importer-needs §3.1); the design leans on it
  no harder than the stamp does, since the stamp doesn't know what a session loaded either.
- **A3. Every read is recorded.** By construction (private fields, the source-level test),
  and checked by shadow mode and the fuzzer (§7).
- **A4. Project names are in namespace keys.** Unchanged (interface-digest-cache §2.2).

What stays as conservative as today: a change to the core; a rebuild; a `Whole` probe.

### 5.5 How it fits what is being built

- **importer-needs stages 1 to 3.** Lifting proofs (stage 1) doesn't touch names.
  `interface_edges` (stage 2) changes which closure a reach is; §5.3 recomputes whichever
  closure the reach uses. Stage 3 splits the header's dependency list into parts A and B;
  the probe list is one list for the whole entry and sits beside them. It is *not* split: a
  lookup made while elaborating a proof decides whether the unit still checks, even for a
  load that skips proofs.
- **Interface digests.** The probe list is in the sealed header, not the entry's body, so no
  digest changes and no fourth exclusion is added to rule 2.
- **Carry-over.** Unchanged. After this, same-build sessions rarely need it.
- **`--jobs` workers** record like any session. **The shipped `std.cache` and the
  playground's bundle** gain the lists; their readers validate as above.
- **The index cache** (`library/index_cache`) already avoids parsing; validation needs a
  by-key map of the index's names, built once per session only when some whole-index digest
  differs.

### 5.6 Costs [estimated]

- Entry size: 5-10 KB of probes on entries that average about 100 KB (measured 2.5 KB to
  582 KB over 18).
- A warm run with an unchanged library: nothing (the whole-index shortcut).
- A warm run after a name was added: a by-key map of the index (about 20k names, around a
  millisecond) and some hundreds of lookups per entry.
- Elaboration: a set insert per table read; I expect under 2%, to be measured in stage 1 and
  logged in the performance log.
- Complexity: one recorder, about a dozen accessors, one validation function, one `FORMAT`
  bump.

## 6. The other half: content

After §5, names behave as Matt expects. Content doesn't yet, for a reason unrelated to the
stamp: **a key covers text, all the way down** (§2.1). Adding an unused function to
`List/Toolkit.sw` re-checks Toolkit, which is fair (the file is the cached unit), and also
the four files above it and every namespace that loads any of the five, none of which can
see the new function. A body edit or a statement edit does the same.

Where each step gets:

| step | status | a new unused function in file `G` re-checks | a body edit in `G` | a statement edit in `G` |
|---|---|---|---|---|
| today | | everything, everywhere | `G` and everything above it | `G` and everything above it |
| this note | | `G` and everything above it | the same | the same |
| digests for std files (interface-digest-cache §1.5, stage B) | designed, not built | `G` and everything above it (a new declaration changes `G`'s digest) | the same, except a *proof* edit stops at `G` | the same |
| **recorded reads for content** | sketch below | `G` only | `G` and what uses that definition | `G` and what uses that statement, and no further unless theirs change |

**Sketch of the last row [estimated; needs its own paper].** The same idea as §5, applied to
what a unit reads from other units instead of to names:

1. *Declarations.* Entries already list every outside declaration they **mention**, by content
   hash, and carry-over already validates namespaces by that list alone
   (`cache/mod.rs:1931-1936`). What is missing is declarations **consulted but not
   mentioned**: a candidate whose type was tried and rejected, a definition unfolded on the
   way to a failure. The kernel environment's accessor could note them.
2. *Tables.* Instances, records, abilities, extensions and the rest: a second digest per
   file, of its entry minus declarations and names. A new plain function doesn't change it;
   a new instance does, and misses everything above, which is right.
3. *Searches.* A unit that ran `auto`, `byFacts` or another tactic that searches its reach
   depends on every lemma there, so it records "searched" and is covered by a digest of the
   reach's statements. A new lemma then re-checks the units that search, and no others.
4. The key shrinks to the unit's own text and modes; validity is the three lists above plus
   §5's probes.

Its soundness question is the same as A3's, over many more read sites (every side table),
which is why it is a paper before it is a build. Its size can be measured before it is
written: for namespaces, a `--carry-over` run after a std commit already shows what would
hit (§2.4).

## 7. Tests that would catch a stale hit

All use small test libraries (`LibraryIndex::build`, made for this) and an in-memory store;
each fills the cache, changes the library, and compares the warm result with a cache-less
session's, diagnostics and hashes both.

**Deliberate: a name that does change resolution must invalidate.** One per row of §3:

1. two `(..)` imports; a name added to the second that the unit uses from the first: warm
   must report `E-AMBIGUOUS`;
2. a std file using an imported short `x`; `Std.x` added at the root: warm must resolve to
   the new one;
3. `x.f` on an alias of `List`; `Alias.f` added: the call moves from `List.f`;
4. a project extension `T.f`; `Std.T.f` added;
5. an alias-fallback call; a second alias function added in an imported namespace:
   `E-AMBIGUOUS`;
6. a constructor with the same short name added to a visible type;
7. a namespace `Std.Foo` created beside an imported qualifier `Foo`; a longer prefix added
   under a field access;
8. a `def x: Nat` in an unloaded file given a function type: `W-LAMBDA-SHADOW` appears warm;
9. a doc link's target removed from an unloaded file: the broken link is reported warm;
10. a dot field gains a target in a file the namespace reaches: a miss; in a file it doesn't
    reach: a hit;
11. a name moved between two files; 12. a name changed from a definition to a type.

**Precision: Matt's model as a test.** A new unused name in an unloaded file: zero misses. In
a loaded file: exactly that file and the files that need it.

**Fail closed.** A test-only unclassified read records `Whole`; the source-level test of
§5.2; "no std entry holds `Whole`" after stage 2 (a whole-std sweep, so the verifier's or
Overmind's).

**Shadow mode's counter** is zero in the existing cache differential tests.

**A name fuzzer**, `task fuzz:names`, for Overmind in compute mode: mutate the library
(add a declaration whose name is drawn from the names and short names the corpus actually
probes, in a random namespace and file; remove one; move one; flip a kind or flag), then
compare a warm check with `--no-cache` over a corpus. Any difference is a stale hit, with
the mutation as the reproducer.

## 8. Stages

| # | what | model | estimate (agent time) |
|---|---|---|---|
| 0 | **Predict before building.** On Overmind, for about 20 of last week's name-adding std commits: fill at the parent, check at the commit with `--carry-over`, count carried against missed std files and namespaces (AoC, `tools/fmt`). Carried is the ceiling for stage 2's hits; the gap to "all" is what §6 would add. | orchestrator's script, Overmind | 20 min |
| 1 | **Record and shadow.** The recorder and accessors (fail closed; precise `Key`, `Namespace`, `Followers`, `File`), the probe list in the sealed header (`FORMAT` bump), validation and the namespace reach check, every dot field stored, shadow comparison and its `Stats` counters, a debug line naming the probe that changed. For all four entry kinds. Tests: §7's deliberate and precision sets against the *would-hit* decision, the fail-closed tests. Trust boundary. | Opus; Fable reviews the accessor list against §3 | 120 min |
| 2 | **Precision, then on.** The per-lookup wildcard rule, `Short` for the alias scan, error notes made lazy where they scan speculatively, doc links' scan; then, once shadow mode has run clean over a few days of std commits and stage 3's fuzzer has run, exact hits from probes. Tests: §7 again, now end to end; no `Whole` in std. | Opus | 60 min |
| 3 | **The name fuzzer** (`task fuzz:names`) and its first Overmind run. Can start beside stage 1. | Sonnet | 60 min |
| 4 | **Paper: recorded reads for content** (§6), if D3990 is yes, sized by stage 0. | Fable | 45 min |

Stage 1 changes no behaviour, so it can merge during the importer-needs stages; it and their
stage 3 both edit the entry header, so they run one after the other.

## 9. Calls I made

- Lookup records over namespace or short-name digests: the same recorder, finer answers.
- Answers come from the static index, not the live table, so validation needs nothing loaded.
- One probe list per entry, not one per part, and outside the interface digest.
- `Whole` as the default for anything unclassified, and shadow mode before real hits.
- The core's digest stays a whole-stamp field; the core's own entry gets probes like any
  other (its doc links read the index), since the core is a third of the cold second.
- Instances need no digest of their own (§3, option F).
- The namespace reach check recomputes from stored needs rather than recording a
  short-name probe per dot field: fewer false misses for common method names.
- Measuring with a scratch copy of std, edited there (§2.5): the brief allowed a read-only
  probe of the worktree's std; the copy is what let one name be added.

## 10. Decisions for Matt

**D3989: Should a cache entry be valid when the name lookups it made still have the same
answers, instead of when no std name anywhere has changed?**
*The problem:* adding any name to std throws away every cached std file, the core, and every
project's cached namespaces, about 18 times a day here; a one-line program goes from 0.07 s
to 1.3 s, `tools/fmt` from seconds to minutes. *The change:* each entry lists the questions
it asked about names, and is reused when they all still have the same answers; anything the
recorder can't describe counts as "depends on every name", as today. It runs first in a
shadow mode that changes nothing and compares its prediction with every real re-check, and is
switched on after that and a fuzzer come back clean. *What it should do:* a new function
nobody uses re-checks its own file and the files built on that file, and nothing else: 0.07 s
instead of 1.28 s when the program doesn't load the file, about 0.35 s instead of 1.33 s when
it does (measured and estimated, §1). A name that does change what some code means still
re-checks that code; twelve tests pin that. *Why it is yours:* it replaces a blunt, obviously
safe rule at the cache's trust boundary with a precise one whose safety rests on the recorder
seeing every lookup. **[rec: yes.]**

**D3990: Commission the second paper, on re-checking only what uses an edited definition?**
*The problem:* after D3989, editing a std file still re-checks every file and namespace built
on it, even those that use nothing that changed, because a cache key covers the text of
everything below. Your example, a brand new unused function, would still re-check the files
above the one it was added to. *The change:* a design note for validating an entry by what it
actually read (the declarations, the tables, whether it searched for lemmas), sketched in §6.
*What it should do:* a new unused function re-checks one file; a body or statement edit
re-checks only its users. How much time that is gets measured first (stage 0). **[rec: yes,
after stage 0's numbers and stage 1; it is the larger half of your model, and a harder
soundness question than this one.]**

## 11. Findings, and what this note doesn't cover

- **F1.** A namespace entry stores a dot field in its needs only if some std function has
  that name when it is written (`library.rs:1289-1293`). Harmless under today's stamp;
  stage 1 stores them all.
- **F2.** `instances_beside` skips an instance whose interface or type isn't a data type
  (`library.rs:758-763`, the `continue`s): such an instance could sit in a file its users
  don't reach, and then be found only in sessions that happened to load it. I read the rule,
  not the instances; worth a ticket to list any that exist. Not made worse by this note.
- **F3.** The alias fallback scans every key in the table on each use (`dot.rs:1661`);
  alias-dot-lookup.md §3 asked for an index instead. Stage 2 needs it for precision anyway.
- **F4.** With only the core missing, P1 took 0.50 s against 0.07 s warm, more than
  core-cache.md's 0.1 s for elaborating the core. Carried replays may be slower than exact
  ones, or a core miss costs more than the core; not investigated.
- Not covered: compiler rebuilds (carry-over's job); the content half beyond §6's sketch;
  how often real std commits change a probed answer (stage 0 measures the ceiling, shadow
  mode the truth); the two facts about other systems are recalled, not looked up.
