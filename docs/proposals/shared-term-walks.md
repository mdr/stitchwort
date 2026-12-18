# Long `∨` and `∧` goals: where the time goes, and what would make them linear

SW-7232, 18 Dec 2026, Opus, paper lane. Code read at `c99ad073e`; probes run with
that commit's release binary (one run each, `nice -n 15`, `STITCHWORT_JOBS=2`,
`check --no-cache --timings=all`), two of them under macOS `sample`. Nothing
built. Status: proposed, one question for Matt (§8).

Labels: **[measured]** run for this note; **[profile]** from a `sample` of the
run named; **[read]** seen in the code, with the place; **[estimated]** a
guess, with the reasoning; **[memory]** from memory of another system, not
re-checked.

## 0. Summary

- **The problem.** `auto` on a goal of `k` atoms joined by `∨` (or `∧`) gets
  slow fast: 0.13 s at 100 atoms, 6.3 s at 400, 37 s at 700 **[measured]**.
  The evaluation steps grow with `k²`, the time with `k³`.
- **The brief's premise is only half right.** The proof term is quadratic as a
  tree, as SW-7226 found. But it is not shared in memory either: the
  read-back that writes the proof out copies, and a type's arguments inside a
  value (`Value::Data`) are an owned `Vec`, so copying the value of
  `p ∨ (q ∨ …)` copies the whole chain. The extra factor of `k` in the time is
  that copying: 96% of the busy samples at 700 atoms, and 99% for a
  hand-written `Inr (Inr …)` proof at 600 atoms are cloning, freeing and
  allocating values **[profile]**. No term walk shows up on its own.
- **The change, in stages.** (1) Share a type's arguments in values, as a
  constructor's fields already are (`Rc<[Value]>`), with a pointer check where
  values are compared. That takes the time from `k³` to `k²`: about 6 s to
  under 1 s at 400 atoms, and a hand-written 600-way `Inr` chain from 17 s to
  well under a second **[estimated]**. (2) Make `auto`'s proof of a long `∨`
  or `∧` linear at the source, the way SW-6572 did for membership, through
  std's `List.Any` and `List.All`. (3) Don't build pointer-memoised walks or
  hash-consing now: every walk would need one before any of them pays, and
  the only large proof terms measured come from these two shapes.
- **What it should do.** Long `∨`/`∧` goals by `auto` check in time linear in
  their length (SW-6572's membership fix went from 11.9M to 256k at 400 items,
  **[cited]**), and every check that copies large type values gets cheaper.

## 1. The measurements

### 1.1 `auto` on a long disjunction

SW-7226's probe: `def probe (n: Nat) [auto ok: n = 1 ∨ … ∨ n = k]: Nat := n`,
then `def main: Nat := probe k`. The row is `Main.main`, where the obligation
is discharged **[measured]**:

| k | elab ms | kernel ms | total ms | steps | term nodes | largest read-back |
|---|---|---|---|---|---|---|
| 50 | 19.8 | 5.0 | 24.8 | 174,685 | 7,276 | 6,722 |
| 100 | 105.5 | 25.7 | 131.2 | 566,910 | 27,051 | 25,947 |
| 200 | 675.1 | 168.0 | 843.1 | 2,003,860 | 104,101 | 101,897 |
| 400 | 5,120.6 | 1,221.4 | 6,342.0 | 7,487,760 | 408,201 | 403,797 |
| 700 | 29,092.1 | 8,362.9 | 37,454.9 | 22,238,610 | 1,239,351 | 1,231,647 |

- Steps and nodes go up 3.0 to 3.7 times for each doubling: `k²` (about
  45·k² steps and 2.5·k² nodes).
- Time goes up 6.4 and 7.5 times for the two doublings, and 5.9 times from
  400 to 700 (`(7/4)³` is 5.4): `k³`. Elaboration is about 80% of it and the
  kernel 20%, at every size.
- The same goal with `∧` and `n ≥ i` is the same within 3% at 100, 200 and
  400 atoms (400: 6,525 ms, 7,365,834 steps) **[measured]**. So this is not
  about `∨`: every `Decidable` instance with implicit `{p} {q}` does it.

### 1.2 Named propositions, and proofs written by hand

Three more shapes at `k` = 200 and 400 **[measured]**:

| Shape | k | total ms | steps | term nodes |
|---|---|---|---|---|
| `auto` on `D1 n`, where `def Di (n: Nat): Prop := n = i ∨ D(i+1) n` | 200 | 852.6 | 1,973,126 | 102,114 |
| hand-written `Inr (Inr (… h))` against `D1 n` | 400 | 4.2 | 24,176 | 412 |
| hand-written `Inr (Inr (… h))` against the written-out `∨` | 200 | 523.4 | 213,232 | 1,208 |
| the same | 400 | 4,296.9 | 826,232 | 2,408 |
| the same | 600 | 16,619.1 | 1,839,232 | 3,608 |

What they show:

- **Naming the parts doesn't help `auto`.** It decides the goal as it
  computes, so `D1 n` is unfolded and the proof is the same size as the
  written-out goal.
- **Folded calls do keep a proof small.** Checked against `D1 n`, each `Inr`'s
  implicit arguments are `D(i+1) n`, a folded call, and the whole check is
  linear: 4 ms at 400. That's the existing design working ("big things live
  as values", [term-sharing.md](term-sharing.md) §3).
- **A hand-written chain is small but slow.** Its term is linear (a
  constructor's parameters aren't stored in the term) and the kernel takes
  18 ms at 400, but elaboration takes 4.3 s at 400 and 16.6 s at 600: cubic
  time over quadratic steps. Nothing here is a proof term being walked; it is
  the unifier copying values (§2.2).

### 1.3 Where the time goes

`sample` on the 700-atom `auto` probe and the 600-atom hand-written chain
**[profile]**, busy samples by the function on top of the stack:

| | `auto`, 700 | `Inr` chain, 600 |
|---|---|---|
| `Value::clone`, `Vec<Value>::clone` | 36% | 40% |
| freeing: `detach`, `drop_nested`, drop glue of `Value`/`DataArgs`/`Shared`, `into_unique`, `mi_free` | 44% | 46% |
| allocating: `mi_malloc` and kin, `memmove`, `spec_extend` | 17% | 13% |
| everything else | 4% | 1% |

(5,611 and 1,916 busy samples; `sample` lists only functions with 5 or more,
so "everything else" is a floor.)

And by the caller, for the `auto` probe (the samples are not uniform in time,
since deep stacks slow the sampler; the shares are rough):

| Caller | Share of the elaborating thread | What it does |
|---|---|---|
| `lift`'s `unrefine_before` → `zonk_solved` → `quote_as_written` | about 56%, in four calls: `parts`, `captures`, `parts` again, `proof_in_spine` | reads `auto`'s solution back to a term, four times over |
| kernel `check_app` → `found_as_expected` → `conv` | about 29% | compares each argument's type with the one expected |
| `auto`'s search: `instantiate`, `unify`, `rename_in`, `size` | about 12% | solves `Decidable.or`'s `{p} {q}` |
| `termination::Walker::walk` | seen in the kernel phase (a quarter of an earlier, kernel-only sample) | looks for recursive calls in the body |

Under each of the first three, the time is in cloning and dropping `Value`s,
not in the callers' own work.

## 2. Why it is quadratic, and why it is cubic

### 2.1 Quadratic: the proof is a tree at every stage

`auto` proves `p₁ ∨ (p₂ ∨ …)` by `Decidable.or {p₁} {p₂ ∨ …} d₁ (Decidable.or
{p₂} {…} d₂ …)`. Each level's `{q}` is the rest of the disjunction, so written
out the proof has about `k²/2` atoms (SW-6572, SW-7226).

The brief supposed that this is a DAG of size `O(k)` in memory, walked as a
tree. It isn't, anywhere:

- **Values.** The unifier solves `?q` with the value of the goal's right part.
  A value of a type applied to arguments is `Value::Data(DataId, DataArgs)`,
  and `DataArgs` is an owned `Vec<Value>` (`crates/core/src/value.rs:32`,
  `:144`) **[read]**. A constructor's fields are shared (`Values`, an
  `Rc<[Value]>`, `value.rs:882`, "Fields are shared, so copying a value … is
  cheap"); a type's arguments are not. So the solution is a deep copy.
- **Terms.** Read-back (`quote_as_until`, `value.rs:5882`) writes a value out
  node by node and keeps no record of what it has seen
  ([term-sharing.md](term-sharing.md) §2.1). The 1.23M-node read-back at 700
  atoms is the proof written out in full.

### 2.2 Cubic: copying a proposition costs its size

Because `DataArgs` is owned, cloning or dropping the value of `p ∨ (q ∨ …)`
costs the length of the chain. And the hot loops clone at every step:

- **Conversion** pushes each pair of arguments as owned values: `push_all`
  clones `x` and `y` (`value.rs:6976`) **[read]**. Comparing two `k`-long
  chains therefore clones `k + (k−1) + …`: `k²/2` per comparison. The kernel
  does one per level of the proof: `k³/6`. The `identical` quick check
  compares `Data` arguments without a pointer test (`value.rs:9535`), so it
  can't short-cut either.
- **Read-back** clones and drops arguments as it visits them (`visit`,
  `value.rs:6199`, with `DataArgs` drop and `detach` under it in the profile).
- **`auto`'s `size`** (`crates/elab/src/auto.rs:2666`) calls
  `force(g, value.clone())` at every node it counts: quadratic per call, on a
  value it sizes once per premise.
- **The unifier** (`unify_step_rest`, `forced_rules`, `unify_shapes`) clones
  values the same way: the whole cost of the hand-written `Inr` chain.

The step counter doesn't see any of this: a clone takes no step. That is why
the budget (steps) grows as `k²` and the clock as `k³`.

## 3. What earlier notes decided or found

- **[term-sharing.md](term-sharing.md) (SW-2660, Fable, 10 Nov).** Values are
  shared, terms are trees, read-back copies; a shared value written out is one
  of five sources of runaway memory, and the smallest. It weighed DAG terms
  with memos, hash-consing and `let`s emitted by read-back, and recommended
  none of them "until a real program needs them, or until Stitchwort grows
  automation that writes large proof terms" (its question 3, still
  unanswered). It showed that a content hash can be computed over a DAG and
  still be a function of the tree (a Merkle hash, §6 here). And it found that
  `let`s from read-back risk being substituted back (SW-2512). New here: its
  "values are shared" doesn't hold for a type's arguments, which is where this
  case spends its time.
- **[persistent-environment.md](persistent-environment.md) (SW-7112).** The
  same kind of cost one level over: copying a closure's environment on each
  new binder. Separate fix, same lesson: an owned sequence copied in a hot
  loop.
- **[sharing-repeated-calls.md](sharing-repeated-calls.md) (SW-2325)** and
  **[memoise.md](memoise.md) (SW-6593)** are about compiled programs (merging
  repeated calls, memoising functions). Not relevant to checking, except the
  principle that a `let` the user writes is how sharing is asked for.
- **SW-6572** fixed list membership by deciding `List.Mem` with
  `List.decMem` before unfolding: 400 items from 11.9M to 256k (about 640·k).
  SW-7226 measured the general `∨` case and suggested the same at the source.

## 4. The walks, ranked

For making checking linear in the size of a shared proof, these are the walks
that would each need a memo keyed by pointer (or hash-consed terms). Share is
from §1.3; "pure" means the result depends only on the subterm, so a memo by
pointer alone is sound.

| Walk | Where | Share | Pure? | A sound memo key |
|---|---|---|---|---|
| Read-back (`quote_as_until`), four times per declaration in `lift` | core `value.rs:5882`; elab `lift.rs:2354` | ~56% | no: writes levels as indices, so depends on the depth | (value pointer, depth); needs shared `DataArgs` first, or a `Data` value has no address to key on |
| Kernel `conv` | core `value.rs:6537` | ~29% | yes, for two values at one level: a value is equal to itself | a pointer-equality test (no table); pair memo already exists for calls |
| Kernel `infer`/`check` (rebuild the term they check) | core `check.rs` | in the 29% | no: depends on the context's types | (term pointer, context) or closed subterms only, which needs each node's loose-variable range |
| Kernel evaluation | core `value.rs` | small here | no: depends on the environment | (term pointer, environment pointer) |
| Unifier `rename`/`rename_in` | elab `unify/solve.rs:486`, `:557` | in the 12% | no: depends on the renaming and depth | (value pointer, depth) within one call |
| `auto`'s `size` | elab `auto.rs:2666` | in the 12% | yes | value pointer; or just stop cloning (§2.2) |
| `termination::Walker::walk` | core `termination.rs:534` | kernel phase | yes for "mentions the group" | term pointer |
| Zonk, `lift`'s `captures`/`parts`/`proof_in_spine` | elab | inside read-back | free variables: yes in local indices, shifted at use | term pointer |
| Hash | core `hash.rs` | not seen | needs a new hash (§6) | term pointer, for one declaration |
| Check cache codec | elab `cache/codec.rs` | not seen | already writes shared sub-terms once | done |

Under binders: a de Bruijn term means different things at different depths
when it has free indices, so a memo keyed by pointer alone is sound only for
results that don't depend on the context (size, hash, the free variables in
local indices, "mentions this definition"). Anything else needs the depth or
context in the key, or the memo restricted to closed subterms, which means
caching each node's loose-variable range: a node header, as Lean has
**[memory]**. Lean's kernel avoids most of this by opening binders with fresh
named variables, so the terms it caches never have loose indices
**[memory]**.

**The memo's cost on ordinary terms.** Memoise only nodes whose reference
count is above one. A node reached twice in one walk is shared, or sits under
a shared node, so memoising the shared nodes alone catches every repeat. On a
term that isn't shared, the cost is one count read per node, about 1% of a
walk **[estimated]**; a hash-table insert on every node would be 20 to 50 ns
against a 5 to 10 ns visit, so two to five times slower **[estimated]**. The
memo must hold the nodes it keys on, so an address isn't reused while it is
in use. Lean's term-replacing pass caches only shared nodes this way
**[memory]**.

**The catch.** The walks are a chain: if read-back writes a DAG but `lift`'s
passes, the hash, the termination check and the kernel's `infer` don't keep
it, the tree comes back at the first that doesn't. Nothing gets faster until
the last walk is done. That's [term-sharing.md](term-sharing.md)'s three to
five weeks of Opus lanes, with kernel memos in `infer` and evaluation.

## 5. The options

### A. Share a type's arguments in values

**The change.** `DataArgs` becomes `Rc<[Value]>`, as `Values` is (or reuses
`Values`), with copy-on-write where code changes arguments in place (it has
`DerefMut` today). `identical`'s `Data` arm and conversion's `push_all` test
the two argument sequences for pointer equality first, as the `Ctor` arm
already does (`value.rs:9540`).

- **Soundness.** No rule changes. A value is immutable once built, so sharing
  its arguments changes no answer; two values with one argument sequence are
  equal by reflexivity. It is in `crates/core`, so it is trusted code, and
  freeing must stay iterative for deep chains (SW-2482).
- **Cost on ordinary checks.** One more allocation header per `Data` value
  built; clones and drops become a counter change. Constructor fields made the
  same trade. Net within ±2% on std and the benchmark **[estimated]**,
  measured in the stage.
- **Gain.** Time drops from `k³` to the step count, `k²`. At the measured
  rate of about 10M steps a second, 400 atoms from 6.3 s to about 0.75 s, 700
  from 37 s to about 2 to 3 s, and the hand-written 600-way chain from 16.6 s
  to well under a second (its steps are 1.8M) **[estimated]**. It helps
  anything that copies large type values (deep `List (List …)`, long
  `Vec a n` indices), not just this case. With the pointer test, the
  conversion of a `let`-bound proposition with itself is constant (option C).
- **Work.** One Opus lane: `DataArgs` is used at about 645 places that build
  `Value::Data`, mostly through `From<Vec<Value>>`, so the change is mostly
  local to `value.rs` **[read]**.

### B. Memoised walks by pointer, or hash-consing

As §4. Sound under the keys given there; only pays when every walk in the
chain has its memo; puts memos in the kernel's `infer` and evaluation, which
are today plain recursive walks. Gain: the auto case becomes linear in the
DAG, once A has made the values a DAG. Cost: weeks; the kernel's first
caches. Not now.

### C. `let`-bound propositions at the source

Read-back of `auto`'s proof could write a proposition met twice as a `let`
and refer to it (term-sharing.md's option (c), limited to one tactic's
output).

- **Does the kernel's `let` keep the walks linear?** It does not unfold it.
  `infer_let` (`check.rs`) checks the value once, binds the variable with
  that value, and checks the body under it; a reference is the variable, and
  its type and value come from the context **[read]**. Since SW-7113 a run of
  nested `let`s has its free variables found in one pass. So the term and
  every term walk become linear. Conversion then meets clones of the one
  value: constant time with A's pointer test, linear without (each clone is a
  deep copy today) **[read, inferred]**.
- **Soundness.** No kernel change: the kernel checks the `let`s.
- **Cost.** Read-back needs to know a value is shared: only possible after A,
  by reference count, and with a table of values it has written, so a cousin
  of B's read-back memo. Every pass after it sees `let`s in proofs; SW-2512
  showed a pass that substitutes them back is exponential.
- **Gain.** Linear for every tactic whose proofs repeat a proposition, not
  just `∨`/`∧`. But it changes what read-back writes everywhere it runs
  unless restricted to `auto`'s solution, and the `lift` passes would need to
  keep the `let`s.

### D. A std shape for long `∨` and `∧`

Std already has `List.Any p xs` and `List.All p xs`
(`crates/elab/src/std/core/ListOptionPair.sw:103`, `:109`), and `List.Mem` is
`List.Any (y => y = x)`; SW-6572's `decide_listed_membership`
(`auto.rs:971`) decides `List.Mem` with `List.decMem` before anything is
unfolded.

- **The change.** When `auto` meets a goal that is a chain of `∨` (or `∧`)
  longer than a threshold, it proves it through a list: the atoms become a
  list literal, written once; a std lemma turns the list form into the chain;
  a std `Decidable` instance decides it by recursion over the list, so its
  implicit arguments are folded calls (`List.Any p rest`), as in the `D1 n`
  probe. The chain ends `pₖ`, where `List.Any` ends `pₖ ∨ Void`, so the
  conversion is a std lemma (or a non-empty variant of `List.Any`), not
  computation. Atoms that share a shape `x = cᵢ` can go through `List.Mem`
  and `decMem` directly.
- **Soundness.** None at stake: std lemmas and an elaborator choice, checked
  by the kernel. The proved-tool rule doesn't apply.
- **Cost.** A heterogeneous list of decisions (each atom has its own
  `Decidable` instance) needs a small design: a list of `(P, Decidable P)`
  pairs, or a recursion that finds each instance as it goes. `auto`'s
  messages for a false chain must not change.
- **Gain.** Linear in `k` at the source: SW-6572's 400-item case went from
  11.9M to 256k **[cited]**; the `∨` and `∧` cases should be the same order
  **[estimated]**. Only for these two shapes; another `Decidable` instance
  with large implicit propositions would need its own.

### E. Not considered further

Leaving the implicit `{p} {q}` out of a definition's application in the
kernel, to be inferred from the expected type as constructor parameters are,
would make the term linear without any sharing. It is a change to what the
kernel's terms are and how it checks applications: a kernel design of its own,
for a case A and D cover.

## 6. Content hashes

Today's hash feeds one BLAKE3 stream with each node and then its parts, left
to right (`hash.rs`). A DAG-aware walk can't give that value without replaying
each shared part's bytes, which costs the tree. The Merkle form
(`H(tag, own fields, children's hashes)`, memoised per declaration) is a
function of the tree, so equal trees hash equal however they are shared, and
computing it costs the DAG; but it is a different value from today's, so
every hash changes once (migration cost doesn't count, D2303). Details are in
[term-sharing.md](term-sharing.md) §3. A and D don't touch hashing: A changes
values, not terms, and D changes the proof term itself, which is then hashed
as any other. Only B needs the Merkle hash; C hashes the `let`s it writes,
which is content-based but changes the hash of every proof it touches.

## 7. Recommendation and plan

A, then D; not B or C now.

1. **Stage 1: share `DataArgs` (option A).** One Opus lane in `crates/core`,
   reviewed by Opus as kernel-adjacent code. Measure before and after: the
   §1.1 probes at 100, 200, 400 and 700 (expect time to follow steps, `k²`,
   with 400 atoms under 1 s), the §1.2 hand-written chain at 400 and 600, and
   the verifier's hash snapshots (unchanged: no term changes). The benchmark
   and a std check time over the batch are Overmind's, within ±2%.
2. **Stage 2: `auto`'s long `∨`/`∧` through `List.Any`/`List.All` (option D).**
   A short design on the ticket first (the instance shape, the threshold, the
   false-goal message), then a Sonnet lane on SW-7226. Measure: the probes'
   steps linear (target under 1,000·k at 400 atoms), and the existing `auto`
   example snapshots unchanged except the proof terms' hashes.
3. **Stage 3: only if a real program needs it.** Check the run's largest
   read-back table (`STITCHWORT_TIMINGS`, which already exists) over the
   corpus in Overmind's rolling check. term-sharing.md's §2.4 found nothing
   over 106k nodes. If a real declaration comes close, the first walks to
   share are read-back and the `lift` passes, with option C limited to
   `auto`'s output, before any memo in the kernel.

Implementation choices I've made: the reference-count rule for any future
memo (§4); A's pointer test in both `identical` and `push_all`; D before C,
because D has a measured precedent and no effect outside `auto`.

## 8. Questions for Matt

**Q1: share the arguments of type values in the core (stage 1)?** The
problem: copying a long proposition copies all of it, which makes long `∨`/`∧`
goals and long hand-written `Inr` chains take seconds (6.3 s at 400 atoms by
`auto`, 16.6 s for a 600-way chain written by hand, measured). The change:
`Value::Data`'s arguments become shared, as constructor fields already are,
with a pointer-equality test where values are compared. It changes trusted
code in `crates/core` but no rule of the kernel. What it should do: time
follows the step count, about 0.75 s at 400 atoms and under 1 s for the
600-way chain (estimated); ordinary checks within ±2% (estimated, measured in
the stage). **[rec: yes]**

term-sharing.md's question 3 (leave terms as trees) is still open; this note
supports it with the trigger it named now met, since `auto` does write large
proof terms, but they come from two shapes that stage 2 fixes at the source.

## 9. Findings to file

- `auto`'s `size` clones the value at every node it counts
  (`auto.rs:2666`): quadratic per call on a deep proposition, separate from A.
- `lift` reads `auto`'s solution back four times per declaration (`parts`,
  `captures`, `parts` again, `proof_in_spine`, each through
  `unrefine_before` → `zonk_solved`): about half the elaboration time at 700
  atoms. Once would do, or each could reuse the first's term.
- The step counter doesn't count copying, so the budget clock (11.5M at 400
  atoms, SW-7226) understates the time by a factor that grows with `k`.
- The hand-written `Inr (Inr …)` chain against a written-out `∨` is cubic in
  elaboration (§1.2): a reproducer for stage 1 that doesn't involve `auto`.
