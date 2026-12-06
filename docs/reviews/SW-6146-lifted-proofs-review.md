# SW-6146 review: proofs in computing definitions lifted to sealed theorems

Reviewer: Opus review lane, 6 Dec 2026. Scope: `git diff main...lane/SW-6146`
(`crates/elab/src/lift.rs`, `check.rs`, `decreasing.rs`, `local.rs`,
`matching.rs`; `docs/proposals/importer-needs.md` §3.2 "As built"; the new
example; 58 hash snapshots). The claims checked are the ones in that
section and in `docs/core.md` (rule F, sealed theorems).

## Summary

The design is sound and the code mostly does what the note says. Nothing
unchecked gets admitted. Each lifted theorem is declared with
`kernel::declare_def` and admitted with `kernel::define_group`, so the
kernel checks it. The owner is checked against the theorem's statement. A
proof left inline is just the term it was before the change. Computation
can't change: rules F, I, K and S never read a proof, so a sealed call
computes exactly as the inline proof did while checking, and a running
program erases both.

The one real defect is a **regression where the checker accepts less than
before**. It is in the motive-check stand-in (`check_motives_later`). When
a body has a generalised `match` whose motive is checked at lifting, every
lifted proof is zonked fully to build its stand-in. A proof that contains
another `match` (not lifted yet) then makes the whole definition fail with
a misleading `E-MATCH-MOTIVE`. A proof that contains an open goal `?`
leaves the definition unchecked, where before it was checked assuming the
goal. Both reproduce on the lane's release binary and pass on `main`'s.

Two smaller claims are weaker than the note says. "Only the theorem moves
when a proof is rewritten" holds only while the proof uses no variable
outside its statement and the hypotheses. And the restore around the
motive checks leaves the `arounds` cache keyed to a trail length the
restore has invalidated.

**Verdict: merge after fixes:** F1 (with a test), F2 (falls out of F1's
fix); F3 and F4 as a doc line or a small code change; F5 and F6 can be
filed.

## Findings

| # | Severity | Confidence | Where | What |
|---|---|---|---|---|
| F1 | high | high (reproduced) | `lift.rs` `check_motives_later`, `proof_in_spine` | A proof that contains a lifted `match`, in a body with a motive-later `match`, refuses the definition |
| F2 | medium | high (reproduced) | same | A `?` in a lifted proof, in such a body, leaves the definition unchecked instead of checked assuming the goal |
| F3 | medium | high (from code) | `lift.rs` `captures` (`found` seeded with `d.hypotheses`, then `uses(body)`) | The owner's hash still depends on the proof when the proof uses a data variable or `let` not in its statement or hypotheses |
| F4 | low | medium | `lift.rs` `check_motives_later` and `around` | `attempt.restore` shrinks the meta trail, but `decl.arounds` stays keyed by trail length, so a later lookup at the same length can reuse folds computed under the temporary solutions |
| F5 | low | high | `lift.rs` `check_motives_later` | The restore also takes back whatever the motive checks themselves solved or queued (fallback solutions, awaiting helpers, obligations); the old path kept them |
| F6 | low | high | `lift.rs` `inline_proof`, `proof_hypotheses` | Whether a proof is lifted or inlined depends on the proof (it uses `%found`, a hypothesis about the owner, a `let` of a pending call), so changing such a proof still moves the owner's hash; documented in part |

### F1 (high): a proof containing a `match`, beside a motive-later `match`

`check_motives_later` (now in `lift.rs`) solves every proof draft's
metavariable with `proof_in_spine(d)`. That calls `unrefine_call`, which
zonks with `keep = |_| false`. Any metavariable still unsolved in the
proof's body is an error. A `match` drafted inside the proof is exactly
that, because `match` drafts are only solved later, in `resolve_batch`.
Before this lane no proof drafts existed, so the path never ran.

Reproducer (`p5.sw`, checked with the lane binary and with `main`'s):

```
import Std (Nat)

def less (a b: Nat) (fits: b <= a): Nat := a - b

def walkDown (n: Nat): Nat
    decreasing n
:=
  match n with
    | Zero => 0
    | Succ k =>
      match walkDown k with
        | Zero => 1
        | Succ m => less (m + 2) m (rewrite Nat.addComm m 2 then (match m with | Zero => arithmetic | Succ j => arithmetic))
```

- lane: `E-MATCH-MOTIVE a `match` can't be used here: there is no
  definition to lift it into`, on the inner `match`.
- main: `checked`.

The same happens with `[decreasing := (match k with | Zero => arithmetic |
Succ j => arithmetic)]` on the recursive call in the motive-later arm
(`p1.sw`). Without the motive-later `match` (`p2.sw`), or with no `match`
inside the proof (`p3.sw`, `p4.sw`), both binaries accept. Other ways to
put a draft inside a proof hit this too: the `cases` tactic's `family`
(`cases.rs:2172`), and an `auto` obligation solved with a helper's call
(`literal_facts.rs`).

The error message is also wrong: the program has a definition to lift
into.

Fix (S-M, Opus, since it is lifting code): build stand-ins only for the
proof drafts that some motive-later draft's motive actually mentions (its
`extra` and goal metas), which are the only ones the check needs. That
alone fixes p1, p5 and F2's case, where the troublesome proof is somewhere
else in the body. For a mentioned proof whose body still holds an unsolved
draft or goal, zonk keeping the batch's draft and goal metas. If
`lifted_type` then can't proceed, fall back to the old behaviour for that
proof (inline it), not an error. Add p5 (and the `?` case below) as
`examples/accept` (or `examples/goals`) files: each fails on the lane's
code and passes after the fix.

### F2 (medium): an open goal in a lifted proof beside a motive-later `match`

`p7.sw`: `p3.sw` with `[decreasing := ?]` on the inner recursive call.

- main: `walkDown` is checked assuming the goal. `audit` reports seven
  declarations relying on it, and `axioms walkDown` prints the open goal.
- lane: `check` prints the goal but drops "1 declaration relies on open
  goals". `audit` and `axioms` say `walkDown` "isn't finished … so it isn't
  checked".

The likely cause is F1's: `check_motives_later` runs before
`assume_goals`, and `zonk_around` turns a pending goal metavariable into
`goals::open_goal`. Without the motive-later `match` (`p9.sw`), the lane
behaves as main does. This narrows the goals workflow, so it counts as
accepting less. It should fall out of F1's fix (don't zonk proofs no
motive mentions).

### F3 (medium): the hash-stability claim has a gap

The note says: "the statement, and the owner's hash, depend on the context
and the goal only". But the captures are `d.hypotheses ∪ uses(body) ∪
uses(goal)` (the `found` seeded at `lift.rs` around line 2322, then
`uses(&parts[i].0 …)`). So a proof that uses a data variable that's
neither in the goal nor in any hypothesis's type becomes a parameter of
the theorem and an argument of the owner's call. For example, `k` in

```
def twoMore (n k: Nat): Nat := less (n + 2) n (Nat.leTrans (Nat.leAddRight n (k - k)) …)
```

A proof `let` in scope is the same case (`proof_hypotheses` skips
`let`s). Rewriting that proof to stop using `k` changes the theorem's
arity and the owner's term, so the owner's hash moves. The new test
`rewriting_a_lifted_proof_moves_only_its_theorem` passes because both of
its proofs use only `n`, `big` and `small`. I didn't confirm this case by
hash, since there is no CLI that prints hashes; it follows directly from
the capture code.

Fix (S): capture every variable in the spine that the goal or the
hypotheses don't already bring in, `let`s included. A theorem's
parameters cost nothing at run time. Otherwise, narrow the claim in
importer-needs.md §3.2 and core.md to "a proof that uses only its goal's
variables and the hypotheses". Add a second pair to the test, where one
proof uses an extra variable.

### F4 (low): stale `arounds` after the restore

`around()` caches per draft meta, keyed by `meta_trail.len()`.
`check_motives_later` computes arounds for proof drafts while the
temporary solutions are on the trail, then `attempt.restore(mark)` shrinks
the trail. In `resolve_batch`, `solve_with_call` pushes new solutions. When
the trail gets back to the same length, the cached folds are reused,
though they were computed with an inline proof where the real term now has
the theorem's call.

It can't be unsound, because the kernel re-checks. At worst a `let` isn't
folded back, so the term (and its hash) differs from what a fresh
computation gives. That is deterministic, but fragile.

Fix (S): `self.decl.arounds.borrow_mut().clear()` after the restore.

### F5 (low): the restore takes back more than the stand-ins

The old path kept anything the motive checks solved. The new path (only
when the batch has a proof draft) takes back all of it: fallback
solutions made in `zonk_reporting`, obligations, awaiting helpers, and the
queue. I found no case where this changes a result, since those are
re-derived later. But the two paths now differ in more than the
stand-ins. A narrower undo (take back only the proof metas' solutions)
would keep them alike.

### F6 (low): inline versus lifted depends on the proof

`inline_proof` decides from what the proof mentions (`%rec` in its
captures, a pending or joined definition in its body). So changing a proof
from one that uses `%found` or a fact about the owner to one that doesn't
flips it from inline to lifted, and the owner's hash moves. The note
covers the cases but not this consequence. Add a sentence to the note.

## Checked and sound

- **Trust (T1).** Lifted theorems go through `declare_def` (with
  `theorem` set) and `define_group`. Proofs are always single-member
  components, and `inline_proof` catches every pending or joined
  reference, so a proof never joins the owner's group. The motive-check
  stand-in is elaborator-only and is taken back on every exit (the closure
  returns `Result`; `restore` runs after it on `Ok` and on `Err`). The
  kernel re-checks the real helper types later. Nothing is admitted on the
  elaborator's word.
- **Statement against proof.** The theorem's type is the goal as written
  (`named`, or the walk's unforced `expected`), closed over captures and
  hypotheses. The kernel checks the body against that type, and the
  owner's call against the expected type, by conversion. Extra hypothesis
  parameters are passed as variables, so the instantiated statement is the
  original goal. Hypotheses whose types name a compiler variable (`%rec`
  through `%found`, or a `let` whose value is a `%rec` call, which quotes
  to the call) or an unfinished definition are left out, and a proof that
  uses one is inlined through the `%rec`/pending checks.
- **Rule F / computation.** `byComputing` through `%step`: the example's
  `digitsOf1234`, `twoMoreOf5`, plus `inLet`/`viaUnfold` in my probe
  (`p6.sw`) and `down3` (`p9.sw`), all agree with main. `J` into data on a
  sealed call computes by rule K exactly when it did on the inline proof
  (ends equal); a data `match` on a proof computes by rule S, which reads
  no proof. A `case` in a proof-valued tree was already frozen, so a
  proof that "computes to `Refl`" never helped before either. Fuel
  recursion (`%go`) recurses on `k`, never on the proof `h`. An
  `Acc`-style match on a proof is rule S either way.
- **`unfolding` clauses.** A proof theorem in an `opaque def … unfolding
  two` gets the owner's list through `opaque_helper`, as local theorem
  helpers already did, so a proof that needs `two`'s body still checks
  (`p6.sw` `viaUnfold`).
- **Native and runtime pins.** I ran `pinned_hashes::every_binding_by_hash_applies_to_the_library`
  on the branch: it passes (48 s). The prelude's moved hashes switched no
  native off.
- **T2.** Whether a proof is lifted depends only on the body, the
  group and the owner (`lifts_proofs`, `inline_proof`), never on what is
  loaded. `reuse_helper` is skipped for proofs. The `%proofN` names are
  hidden from search, `doc`, `uses`, coverage and the counterexample
  search by the existing `%` filters. A changed proof leaves the interface
  digest alone, because the owner refers to the theorem by interface hash.
  The motive-later case's stage-3 caveat is recorded in the note.
- **T4.** `%go`/`%step` keep their shape. Only the proof arguments inside
  `%step` change.
- **Numbering.** Proofs are numbered by span start, separately from the
  `match`es, so adding a proof renumbers no `match`. Proofs that are later
  inlined still take their number, so inlining renumbers nothing. Adding a
  proof does renumber the later proofs, but names aren't part of any hash.
  Equal spans keep push order (stable sort), which is deterministic.
- **`decreasing_proof_arg`.** It only fires in a `decreasing` body, on an
  `auto` argument whose head is the innermost `%rec`. A tactic already
  lifted is recognised by its frozen meta and isn't wrapped twice.

## Tests run

- Release binary probes, lane against `main`, files in
  `/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/sw6146/`:
  - p1 and p5 fail on the lane only (F1).
  - p7 is checked under its goal on main but left unchecked on the lane
    (F2).
  - p2, p3, p4, p6, p8 and p9 give the same results on both.
- `task test:one -- -E 'package(stitchwort-driver) & binary(library) &
  test(every_binding_by_hash_applies_to_the_library)'`: passed.

## Tickets to file

- **F1 + F2 fix**: motive-check stand-ins only for the proofs a motive
  mentions, with a fallback to inlining, never an error; p5 and p7 as
  example files. Opus, 45-60 min. Blocks the merge.
- **F3**: capture every spine variable, or narrow the claim; plus a second
  hash-stability pair. Sonnet, 30 min. Could go with F1.
- **F4 + F5**: clear `arounds` after the restore; consider undoing only
  the proof metas. Sonnet, 20 min.
- **F6**: one sentence in importer-needs.md §3.2. Orchestrator fixup.

No questions for Matt. The fixes keep the design. F3's choice between
capturing more and narrowing the claim is an implementation call:
capturing more is recommended.

## Re-review of f5909c458 (6 Dec 2026)

Checked: the diff of `f5909c458` against F1–F6; `MetaStore::take_back`;
`proof_captures`; `mentioned_proofs`; probes p1–p9 rerun with the lane's
release binary (built 12:19, after the commit), plus two new probes (p10,
p11); the two new example files; `hash_stability::rewriting_a_lifted_proof_moves_only_its_theorem`
(passes).

**Probes.** p1 and p5 (F1) are now `checked`. p7 (F2) is checked
assuming its goal, and `audit` lists the 7 declarations that rely on it, as
on `main`. p2–p4, p6 and p9 are unchanged and agree with `main`; p8 fails
only on my own wrong theorem, as on `main`. The new
`examples/accept/decreasing-lifted-proof-beside-match.sw` and
`examples/goals/decreasing-goal-beside-match.sw` check as intended.

**`take_back` (trail, epoch, exit paths): sound.** It pushes `(m, old)`
for each taken-back solution instead of shrinking the trail, so:

- a later `restore` to a mark before the stand-ins pops the take-back and
  then the original solve, in order, leaving `m` unsolved;
- a restore to a mark between the two never happens, since no mark taken
  inside the closure outlives it;
- the trail only grows, so the trail-length tests (`unify.rs`, `closing.rs`,
  `check.rs:2591`) see a change, which is the conservative answer, and no
  cache keyed by trail length can meet the same length with different
  solutions;
- `metas_taken_back` bumps the epoch, so glued unfoldings that used a
  stand-in are recomputed;
- `arounds` is cleared too.

On every exit path, `stood` holds exactly the metas solved so far (a meta
is pushed only after `solve_meta`, and `spine_lambdas` runs before it), and
`take_back` runs whether the closure returned `Ok` or `Err`. A failed
`proof_in_spine` that isn't fatal skips that proof; a fatal one propagates
after the take-back. Only the stand-ins are undone now, so F5 is gone.
`assume_goals` now runs with the stand-ins in place: an assumption's type
may then hold a proof written inline where it would later hold the
theorem's call. By rule I that is the same type, and the kernel checks
it.

**`proof_captures`: sound for acceptance.** These are skipped:

- the compiler's `%` variables;
- variables whose quoted type mentions one, or a pending definition;
- `let`s whose type or value does (both quoted at depth `l`, which is the
  right context);
- variables a case split replaced.

So nothing captured forces a proof inline that wasn't inline before. One
effect is about hashes only: a variable or `let` whose type mentions a
`match` helper that ends up joined to the owner's group (a recursive
`match`) passes this test, because it's still a meta at draft time. Once
captured, it makes every proof in its scope inline (`inline_proof` sees
the joined helper in the type). The result is the same as before, only
the owner's hash covers those proofs. That is F6's documented caveat,
nothing more. The capture can't refuse anything either: a captured
variable's type must already be solved for the owner's own term to zonk.

**`mentioned_proofs`: right, but its fallback is incomplete (R1 below).**
It collects the proofs the motive-later drafts mention (their `extra`, goal
and the types in scope), plus those the pending goals mention, then closes
over the proofs those proofs mention. It zonks with `keep = frozen`, and
non-fatal errors are ignored, so the worst a miss can do is the old
failure.

**R1 (medium, reproduced): F1 remains where the scrutinee's own proof
holds a `match`.** p10:

```
match walkDown k [decreasing := (match k with | Zero => arithmetic | Succ j => arithmetic)] with
  | Zero => 1
  | Succ m => m
```

- lane: `E-MATCH-MOTIVE … there is no definition to lift it into`;
- `main`: `checked`.

The motive mentions that proof, `proof_in_spine` can't zonk it (the inner
`match` isn't lifted), so it's "left alone", and then
`check_motive_when_lifted` fails on it. `main` accepts the same motive
with the inline proof's `match` metavariable in it, so the check copes
with a frozen metavariable there.

Fix (S): build the stand-in by zonking with `keep = meta_frozen`, as
`mentioned_proofs` already does. The stand-in then carries the inner
`match`'s frozen metavariable, which is exactly `main`'s situation. Leave
a proof alone only for an open goal. Add p10 to
`examples/accept/decreasing-lifted-proof-beside-match.sw`.

**F3:** fixed. The test's third proof uses `k` and moves only the
theorem's hash. **F4, F5:** fixed (above). **F6:** documented in
importer-needs.md.

**Verdict: merge after fixes: R1** (with p10 added to the accept
example). Nothing else blocks.
