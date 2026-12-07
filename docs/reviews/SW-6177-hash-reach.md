# Review: SW-6177, hashing the reachable part of the transparency set

Fable, 7 Dec 2026. Reviewed commit `3ec52b430` on `lane/SW-6177` against its merge base
with `main`. Read-only: nothing was built or run for this review.

## Verdict: merge, with two small named fixes

The change is sound. I found no pair of declarations with equal hashes and different kernel
verdicts. The two fixes are a missing test and stale wording; neither blocks the merge, and
both fit a follow-up commit.

1. Add a test that an entry reached only indirectly is hashed (finding 1).
2. Correct the stale and imprecise wording (finding 2).

## Why the claim holds

The claim is: checking a definition under its transparency set `T` gives the same result as
checking it under `T ∩ reach`, where `reach` is what `reachable_unfolding`
(`crates/core/src/hash.rs:386`) walks.

**The kernel asks one question of the set.** Every read of `Machine::transparent` in
`crates/core/src` is one of:

- `hidden` (`value.rs:4797`), `transparent.contains(id)` for an `id` the evaluator has in
  hand. `unfold_now` (`value.rs:4362`), `body_seen` (`value.rs:4830`) and the reference
  evaluator (`reference.rs:977`, `1017`, `1129`) all go through it.
- `def_type` (`check.rs:2800`), `is_empty()`: with an empty set it returns the kept
  `ty_value`, otherwise it evaluates the type again. Both give convertible values when no
  name in the type is in the set, so this changes cost, not verdicts (finding 3).
- `Kept::fits` (`value.rs:343`), set equality, which decides whether a kept unfolding may be
  reused. Cost only.

Nothing iterates over the set, and no rule fires because a name is absent from it other than
`hidden` on a name already met. So the set matters only through membership of names the
check meets.

**Every name the check meets is in the walk.** Names enter the evaluator from:

| Source | In the walk? |
|---|---|
| The definition's own type and body (a theorem's own proof included) | yes, `hash.rs:412-415` |
| The type of a referenced definition (`infer`, `def_type`) | yes, `hash.rs:429` |
| The body of a referenced definition when it unfolds | yes, unless it is a theorem (`hash.rs:430`) |
| A data type's parameters, indices, constructor fields and results (η, `case`, projections, constructor typing) | yes, `hash.rs:436-448` |
| `Nat` for number literals and `NumCase`; `List` and `Char` for compact text | yes, `term_mentions` (`assumption.rs:197-207`) |
| `Eq`, `Refl`, `J`, `Quot` forms, sorts | carry no declaration ids (`term.rs:274-300`) |

`term_mentions` covers every `Term` variant that carries an id (`Def`, `Data`, `Ctor`,
`Case`, `Proj`). The stored body is the checked term with annotations and locations kept
(`check.rs:454-458`), so nothing the check read is missing from what the walk reads.

**Theorem bodies.** The walk skips a referenced theorem's body. The kernel never unfolds one
while checking: `frozen` (`value.rs:4808`) is `def.proof && !program_running`, a theorem's
type must be a proposition, and both `unfold_now` and `body_seen` test `frozen`. The walk
skips on `theorem`, the kernel freezes on `proof`, and `theorem` implies `proof`, so the walk
follows at least what the kernel can open (it also follows a plain `def` whose type is a
proposition, which over-approximates). The cases the brief lists:

- `f.unfold` and `f.%body`: `f.unfold`'s statement names `f` and `f.%body`, both plain
  definitions whose bodies are followed.
- Lifted `match` helpers and local definitions: named in the owner's body, bodies followed.
  A local theorem stays sealed in the kernel and is skipped in the walk.
- Instances and dictionaries: plain definitions, bodies followed.
- A running program unfolds everything, but then `hidden` is false for every name, so the
  set is not consulted at all.
- A stated theorem has no body in a session loaded without proofs. Since no theorem body is
  walked, the reached set, and so the hash, is the same on a cold check and a replay.

**Terms conversion makes itself.** η builds a constructor of a data type that is already the
type of the value, so that data type's fields are walked. Rules K and S read no proof. The
natives (`native.rs:50-63`) are six `Nat` functions; one can produce a call of `Nat.add`
without the term naming it (`native.rs:761`, `778`, `838`), which the walk doesn't model, but
`Nat.add` is pinned by content hash and its type and body reach only `Nat`, so no sealed
definition can be reached that way. Compact text expands to `MkChar c Refl`
(`chars.rs:120`), with no definition named.

**The closure.** The hash computes the closure from the raw lists (`hash.rs:393-404`); the
kernel from each member's already-closed set (`check.rs:3643-3658`). These agree, because
each member's set is the closure of its own list, and both add the same opaque, non-theorem
group-mates. Reach is intersected with the closure, not the raw list, which is right: an
entry `s` that arrives only through `D`'s list is hashed if the definition can reach `s`.

**Inheritance.** After this change a definition's hash no longer fixes its whole set, and a
definition `E` that unfolds `D` inherits all of `D`'s set, unreachable entries included
(`check.rs:3647`). That is safe for `E`'s hash, because `E`'s hash recomputes the closure
from the actual lists and includes every member `E` itself reaches. Example: `D` with
`unfolding s` (unreached) and `D'` with no list hash the same; `theorem t: s = 2 unfolding D`
checks and `unfolding D'` does not, but `t`'s reached set is `{D, s}` in the first and
`{D'}` in the second, so the two `t`s hash differently.

**The check cache does not depend on this.** A namespace's key covers its own text and the
interface digest of every namespace in its transitive closure, and the digest holds each
definition's `unfolding` list as written (`crates/elab/src/cache/mod.rs:3509-3523`;
docs/proposals/interface-digest-cache.md §1.2-1.3). So the scenario above is rechecked
whatever the hashes say. The interface hash of a theorem is its statement alone
(`hash.rs:477-493`) and never included the list, so editing a proof still moves no other
hash.

## Findings

### 1. Low: no test that an indirectly reached entry is hashed

`crates/core/tests/it/opaque.rs:925` tests three things: an unreached entry isn't hashed
(two cases) and an entry named directly in the body is. An implementation that looked only
at the definition's own type and body, without following references, passes all three and
the driver test too, and would be unsound: `f := g n`, `g` transparent with body
`n + two`, `unfolding two` or not, would hash the same and check differently wherever `f`'s
check computes through `g`.

The soundness of the change rests on the following, so each deserves one assertion in the
core test file:

- reached through a transparent definition's body (the case above): hashes differ;
- reached through a referenced definition's type only: hashes differ;
- reached through a data type's constructor field: hashes differ;
- reached only through a theorem's proof: hashes equal (pins the one deliberate exclusion);
- an entry in the closure but not the written list (`f unfolding d`, `d unfolding two`, `f`
  mentions `two`): differs from `f` where `d` has no list.

### 2. Low: wording

- `docs/core.md:179` says reaching follows "a body that isn't a proof". The code skips a
  body when the definition is a `theorem` (`hash.rs:430`); a plain `def` whose type is a
  proposition is followed. Say "a body that isn't a theorem's". The sentence also omits the
  data types that literals stand for (`Nat`, `List`, `Char`), which the code follows.
- `docs/core.md:179`, "every term checking the definition meets is built from these": true
  except for the natives' call of `Nat.add` noted above. Worth half a sentence, since this
  paragraph is the soundness argument of record.
- `crates/core/src/erase.rs:247` still says the transparency set "is made from its hashed
  `unfolding` list". The conclusion there holds (the view reads only the definition's type,
  whose names are all reached), but the reason given is no longer true.
- `crates/core/src/check.rs:3546` (`set_unfolding`) ends "hashed": now hashed in part.
- `docs/proposals/opaque-definitions.md:707` says "What is hashed is the list as written,
  not its closure", and argues the closure adds nothing. Add a line pointing at SW-6177,
  since that argument assumed the list was hashed whole.

### 3. Informational: step counts can differ between equal hashes

`def_type` (`check.rs:2800`) evaluates every referenced definition's type again when the set
is non-empty, and uses the kept value when it is empty; `Kept::fits` (`value.rs:343`)
refuses a kept unfolding made under a different set. So a definition with an unreached
entry and the same definition with no list have the same hash and the same verdict, but
spend different numbers of steps. A check within a hair of its step limit could give
`E-RESOURCE` for one and pass for the other. No cache keys a verdict on the hash alone, so
nothing acts on this; it is the only observable difference between two equal-hash
declarations that I found.

### 4. Informational: run bodies and validators

`set_run_body` (`check.rs:3435`) and `set_validator` (`check.rs:5440`) check their term
under the definition's full set, and neither term is in the hash, so neither is in the
walk. A definition whose run body needs `s` unfolded, where its type and body don't reach
`s`, now hashes the same with and without `s` in its list, and `set_run_body` accepts one
and refuses the other. This is not a new class: two definitions differing only in run body
already shared a hash, and run bodies are untrusted. The check cache covers both through
the namespace text and the digest.

### 5. Informational: cost

The walk has no memo and exits early only when every member of the set is reached, so for
exactly the declarations this change is for (a home declaration with unreached entries) it
walks everything the declaration depends on, once per declaration. The lane measured std
load time unchanged (29.8 s against 29.9 s). If homes grow, a per-declaration memo of
"reaches which sealed definitions" would bound it.

## The tests against the claim

- `an_unfolding_entry_the_definition_cant_reach_isnt_hashed`: tests the stability half and
  the direct-mention case. It compares the user's hash too (the helper returns both).
  Missing the indirect cases (finding 1).
- `hash_stability::an_unrelated_definition_earlier_in_a_home_moves_no_hash`: tests the
  ticket's symptom directly, on a definition, a theorem using a sealed function and a
  theorem using the representation, and checks the added name is present. It tests
  stability only, which is what it is for.

## Not done

I did not run the tests or the snapshots, and did not verify that the new driver test fails
without the fix; the lane reports both. I did not read the elaborator's use of the set
beyond confirming the kernel checks each body under `Def::transparent`, since whatever the
elaborator does, the hashed term is what the kernel checked.
