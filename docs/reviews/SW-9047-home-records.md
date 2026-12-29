# Review: SW-9047, proof records in an abstract type's home

Fable, 29 Dec 2026. Reviewed commit `efb40371a6` in the worktree `SW-8616` (detached at
that commit). Read-only: nothing was built or run, so every fault below is by reading, with
the program and commands that settle it.

## Verdict: merge after one change

**No false theorem.** I found no way for the commit to admit a proof of a false statement.
A replayed term was accepted by the kernel under some transparency set, and every
declaration it mentions is compared by interface hash, which for anything but a theorem is
the whole content (`hash.rs:471`, `globals.rs:379`). Opacity only removes conversions, so a
term accepted with some definitions hidden is well typed with all of them unfolded. A
wrong list can therefore only make the cache report a proof that the checker would now
refuse, never a false statement.

**One way to report a proof as checked that no longer checks** (finding 1): the key covers
the list a statement unfolds, but the kernel checks under the list's closure, and a listed
definition's own list is not all in its interface hash. It needs an `unfolding` clause that
names something its definition never uses, so it is rare, and the same gap is already in
definition records outside homes. The change is small: cover the closure where the list is
covered. With that and the test for it, merge.

## Findings, by weight

### 1. The key covers the list, the kernel uses its closure (medium; change before merge)

The kernel checks `T` under the least set holding `T`'s list and, with each member, that
member's own set (`check.rs:4184`, the loop at `4248` to `4262` follows
`unfolded.transparent`). The record's key hashes `T`'s direct list, each member by path and
interface hash (`proof_record.rs:629` to `636`); `Ask::Sealed` answers the same
(`abstract_types.rs:277`). But since SW-6177 a definition's hash covers only the members of
its set that its own type and body reach (`hash.rs:386`, `886`). A member it doesn't reach
is in no hash, and not in a read-list answer either: `decl_answer` adds `unhashed(.., false)`,
which leaves the list out (`shadow.rs:1003`, `1381`). `docs/proposals/opaque-definitions.md`
§6.6 argued "the closure is a function of the referenced declarations, whose hashes cover
their own flags and lists"; its own SW-6177 note says that premise went.

Program (`src/Q.sw`, `src/P.sw`):

```
namespace Q

opaque def secret: Nat := 5

opaque def other: Nat := 6
```

```
namespace P

import Q (secret, other)

abstract type Floor = { taken: Nat }

opaque def width: Nat
    unfolding secret
:= 0

theorem secretIsFive: secret = 5 := byComputing
```

`P.width` is sealed, so `secretIsFive` unfolds it (`sealed_before`), and through it
`Q.secret`: the first check should accept. Edit: `unfolding secret` becomes
`unfolding other`. `P.width`'s hash is the same (neither is reached from `0`), so the
statement hash, the `Sealed` answer and every other answer on the theorem's list are the
same. Expected after the fix: the theorem is elaborated again and refused (`E-REFL`,
`Q.secret` is hidden). Predicted now: its record is replayed and the check accepts.

To settle it, as a case in `abstract_homes.rs`:

```rust
let project = Edited::new("closure", &[("src/P.sw", p), ("src/Q.sw", q)], 1);
assert_eq!(project.edit("src/P.sw", &with(p, "unfolding secret", "unfolding other")), (0, 1));
assert!(!accepted(&project.dir));
```

(`checked` compares the warm run with a fresh one, so it fails there if I am right.) By
hand: `check`, edit, `check`, then `check --no-cache` and `check --verify-cache` in the
project: the last two should refuse where the second accepts. If the first `check` refuses
(the elaborator not opening the closure), the finding falls and the verdict is merge.

The same root reaches three more places:

- **Definitions in a home**, whose records hit after an edit only since this commit
  (`Ask::Sealed` replaced the scan): `opaque def five: Vec Nat secret := [1, 2, 3, 4, 5]`
  after `width`, same edit.
- **Closed computations outside the home** (finding 3): `theorem t: P.width + secret = 5 :=
  byComputing` in a namespace that imports both.
- **Already in `main`, outside any home**: `theorem secretIsFive: secret = 5 unfolding width
  := byComputing` with no abstract type. It has a written clause, so it gets a definition
  record (`deferral.rs:75`), keyed by a list on which `P.width` is answered without its
  list. Worth the same test; a ticket of its own if it fails.

A replay also puts the recorded full hash in the cache (`proof_record.rs`, after
`admit_proof_record`), which says "may unfold `Q.secret`" for a theorem that no longer can.

**Change.** Wherever a list is covered, cover what each member brings: in the statement
hash, in `sealed_answer`, and in `unhashed` for an opaque definition, add its transparency
set (path and interface hash each, sorted). To keep an edit to an unrelated sealed
definition from moving every reader, the members of the same home's `sealed_before` may be
left out of `unhashed`'s part, since `Ask::Sealed` covers them.

### 2. A proof's data helpers are sealed definitions for everything after it (low; ticket)

`is_sealed` is "opaque, not a theorem, not an instance, in a home" (`abstract_types.rs:222`).
A helper lifted from a home theorem's proof is opaque (`opaque.rs:224`), and is a theorem
only if its result is a proof (`lift.rs:2800`). So a local `def`, or a `match` whose result
is data, inside a proof is on the list of every later declaration of the home and of the
namespaces beneath it. Sound (it is there by content), but an edit to that proof then
checks everything after it again, against `shadow.rs`'s "not when a theorem is edited", and
the tests' only helper is a proof (`byCases`'s `match`), so they don't see it.

```
theorem first: Floor.empty.count = 0 :=
  def zero: Nat := 0
  byComputing

theorem second: 3 = 3 := byComputing
```

Edit `def zero: Nat := 0` to `:= 0 + 0`. The doc's answer is (1 replayed, 1 elaborated); I
predict (0, 2). The fix is to leave a theorem's helpers out of `sealed_for`; no hash moves,
since nothing can reach them. To check as well: under `check --jobs` the interface pass
leaves such a proof out (`plain_theorem` reads the source, which has no clause), so the
helper isn't there and later lists are shorter than in a full check. I couldn't tell by
reading whether the lists as written reach the digest (`cache/mod.rs:4172`); compare `P`'s
digest from `check` and `check --jobs 2` on the program above.

### 3. The commit also turns on records for computing through sealed definitions, untested (low)

Outside a home, `byComputing` on a closed equation makes an opaque helper that unfolds the
sealed definitions the goal reaches (`abstract_types.rs:939`, `lift.rs:556`, marked at
`lift.rs:2302`). That helper was "a mark a record can't hold"; now such theorems are
recorded. By reading it is covered: the helper's list is in the record by path and hash
(V2), each definition `sealed_reach` walks is read with the recorder on, and the homes are
one question. But `abstract_homes.rs` has no theorem outside the home, and the module doc's
SW-9047 paragraph only speaks of homes. Smallest test, `src/R.sw` beside the tests' `P`:

```
namespace R

import P (Floor)

theorem booked: Floor.empty.book.count = 1 := byComputing
```

Cold: one record written. `Floor.count` changed to `floor.taken + 1`: (0, 1), refused.
`+ 7` to `+ 8` in `Floor.spare`: (1, 0). `abstract type` to `type`: (0, 1), accepted.

### 4. Words that no longer hold (note)

- `docs/proposals/declaration-cache.md` §5.1: "none `opaque`, with no `unfolding` list" is
  now true of the source only.
- `docs/proposals/cache-end-state.md` row D: the interface hash covers "everything
  unfolding could reach"; not which opaque definitions a reader that unfolds it inherits.

### 5. Every declaration's list may differ between a whole-project check and one alone (note, older)

`Ask::AbstractHomes` answers with every home the session holds, counting or not
(`shadow.rs:923`), and every signature asks it (`seals`). A home that another namespace
loaded first is in the answer in one session and not the other. Misses only, and three
lists are kept, but worth one run: a project with an abstract type in `X`, `P` not using
`X`; `check`, then `check P`, and read `shadow_would_miss`.

## The five questions

**1. Is everything acceptance depends on in the key or compared at a hit?** Yes, but for
finding 1.
- Sealed bodies and what they mention: interface hash is the full hash for a non-theorem,
  references by their hashes in turn; in the statement hash (`629`), in `Ask::Sealed`, and
  the record's own copy against the fresh list (`1203` to `1205`).
- Opaque helpers' bodies, flags and lists: in the record; outside references are V2
  dependencies; the kernel works the sets out again (`check.rs:3496`).
- Which namespace is the home: `sealing_home` reads the homes through one question
  (`tables.rs:456`) whose answer has `home_counts` per home.
- Sealed or not: `is_sealed` reads the kernel's opaque flag, which is in the hash
  (`hash.rs:886`); the tests' third case covers it.
- `unfolding` clauses: a theorem with a written one still gets no proof record
  (`deferral.rs:75`); in a home the clause comes first in the list, covered in order.
- Time functions: a record's are outside references, so there with the same hash or a
  miss. Copies (`f.%body`) are opaque exactly when the list isn't empty (`opaque.rs:325`),
  so in later lists by content. Whether a time function of a home's definition is sealed I
  couldn't tell; if it is, it only moves lists (a miss).
- Made on demand: `f.eq1` and `f.induct` are theorems, never on a list; made inside the
  proof, the record is refused (`757`); made before, a dependency.
- Natives, options, switches: `namespace_modes` and the compiler, unchanged.

**2. Is the interface hash the full one on every path?** Yes. A sealed definition is never
a theorem, so `has_interface` is false and `interface_hash` is `def_hash`. A definition
replayed from an entry or a record takes its hash from there: the content part is the
content it came with; only the opacity part can be stale, by finding 1.

**3. Why the exclusions, and are the reasons gone?** Stage 2 (`5d2444cdbe`) had no place
in a record for the opaque mark or a list, and replay set neither, so a replayed helper
would have been transparent and the key said nothing of what the proof unfolded; §5.1 tied
records to the deferral rule. Both are answered: the record holds the marks, replay sets
them before admission and puts a statement's list back on a refusal (`1359` to `1377`), and
the key covers the list. What is left is the closure.

**4. Order and concurrency.** Sound. Keys are content, so A, B, A finds A's record, right
again by the same argument (tested). The order of a list is the source's (`291` to `327`)
and is in the answer. A statement's actual list is hashed after the statements are checked,
so a proof record doesn't depend on `Ask::Sealed` being exact; a definition record does,
and there the answer can only have more than the list had (a definition finished during
the component), which never hits. A record is written only for a component that checked
and wasn't cancelled. A sealed definition that failed is a stand-in: V2 refuses a record
that names one. Two writers of one key write the same content.

**5. Do the tests reach the dangerous cases?** The direct ones, well: content, order,
added, removed, unsealed, a used namespace, undo. Missing, smallest first: finding 1's
program; finding 3's; finding 2's; `P.Rooms.two` changed to `Floor.empty.book` (its own
sealed definition, not `P`'s: (1, 1), refused); a sealed definition with an error before
the theorems, then mended ((0, N) after the mend).

## Checked and found sound

- `resolve_unfolding` runs before `proof_record_start` (`lib.rs:5682`, `5759`), so the hash
  sees the list.
- The hit's prefix test allows only the record's own helpers after the fresh list.
- `admission_order` waits for what a group unfolds; a helper that unfolds itself or a
  statement is refused (unit test).
- A refusal leaves nothing: helpers forgotten by the mark, the statement's list put back.
- Lists never hold a theorem (`check.rs:4184`, `opaque.rs:242`), so every member's
  interface hash is its full hash.
- `answer_of` length-prefixes, so path and hash can't run together.

## Tried since (the orchestrator, 29 Dec 2026)

Finding 1's last case, outside any home, happens on a compiler without this commit (batch 120's
source): `P.secretIsFive: secret = 5 unfolding width := byComputing`, with `Q.width` `unfolding
secret`. After the edit to `unfolding other`, `check` accepts from the cache and `check --no-cache`
refuses with E-REFL. SW-9114.
