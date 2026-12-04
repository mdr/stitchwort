# Cost bounds: proving how long a function takes (SW-5533)

**Status:** 2 December 2026. A feasibility note from a paper lane: nothing in the tree
changed. Three questions for Matt at the end (D3872 to D3874).

How claims are marked: **[checked]** read in the code or docs at the place given;
**[measured]** run today with the main checkout's release CLI on scratch files (§2);
**[cited]** from a page or paper fetched today, listed in Sources; **[inferred]**
reasoning, not run; **[estimated]** a number I expect; **[sketch]** Stitchwort text that
was not checked.

## 1. In plain words

**The problem.** Std's docs make 86 claims of the form "O(n)" or "O(log n)"
(`grep -- '--| .*O('` over `crates/elab/src/std`) [measured]. None is a theorem, and
nothing would notice if one became false. Matt's example: joining a list of texts. The
note's first finding is that the folklore answer ("a left fold is quadratic, a right
fold is linear") is true of the definitions the checker computes with and false of the
program that runs: on the real runtime both folds are quadratic, and only `Text.concat`
is linear (§2.2) [measured]. So a cost theorem is worth exactly as much as the cost
model behind it, and choosing that model is the main decision here.

**The change.** Every pure function `f` gets a companion `f.time`, generated the way
`f.induct` is: a function of the same arguments that returns the number of calls `f`
makes. Bounds are ordinary theorems about it (`List.reverse.time xs = xs.length + 2`),
proved by the induction people already use. Built-in operations that the runtime
implements natively get their cost from a small table in std, written to describe the
runtime. An audit compares `f.time` with calls counted by the evaluator on sample
inputs, so a wrong table or a wrong translation is caught.

**What it should do.** `stitchwort doc List.sort` can show a proved bound; a std change
that makes a function asymptotically slower fails a theorem; application code can state
"this solver is linear in its input". The kernel is untouched: no new term form, no new
trusted rule. A hand-written pilot of three function pairs is about an hour of lane time
and tells us the proof burden before any compiler work (§8) [estimated].

**What it cannot do.** Prove anything about seconds. The unit is a call, and the claim
"calls bound time up to a constant" rests on each call doing bounded work, which the
audit tests and no theorem states. Isabelle, the nearest precedent, has the same gap and
says so (§3).

## 2. What exists today

### 2.1 Step counts are deterministic, and track call counts exactly [measured]

`STITCHWORT_STEP_PHASES=1 stitchwort check --no-project-cache --timings=all NS` prints
the evaluation steps (`Budget::total_work`) of each declaration. For
`theorem …: (revNaive (zeros n)).length = n := byComputing`, with `revNaive` the
append-at-the-end reverse, `List.reverse` the accumulator one, and a baseline that only
builds the list:

| n | naive reverse | `List.reverse` | baseline |
| --- | --- | --- | --- |
| 100 | 227,312 | 8,404 | 4,809 |
| 200 | 894,289 | 16,395 | 9,409 |
| 400 | 3,548,289 | 32,395 | 18,609 |
| 800 | 14,136,289 | 64,395 | 37,009 |

From n = 200 up these are exactly `22n² + 70n + 289`, `80n + 395` and `46n + 209` (n =
100 is off by 23 and 9 steps). A hand-written Isabelle-style count gives
`revNaive.time n = (n² + 3n + 2) / 2` calls and `List.reverse.time n = n + 2`. Net of the
baseline, steps are `44 · revNaive.time − 42n + 36` and `34 · reverse.time + 118`. So
the degree and the leading coefficient are predicted exactly, with a per-call constant
(44, 34) that differs by function: steps are calls times a bounded factor, not calls.

Steps are a poor unit for theorems all the same. They count the checker's work
(elaboration and the kernel both evaluate), and a declaration's count depends on what
the session checked before it (`docs/proposals/step-counts-history-free.md`: one
declaration at 934,788 or 2,804,304 steps) [checked].

### 2.2 The checker's model and the runtime disagree about text [measured]

In the checker a `Text` is `MkText (List Char)` and `Text.append` is `List.append` on the
characters (`std/core/Text.sw:26`), which walks only its left argument [checked]. The
runtime (`crates/rt/src/text.rs`) holds a flat buffer with a start and a length, and
`a ++ b` builds a new buffer from both (`prims.rs:694`) [checked].

Joining n copies of `"abcdefghij"`:

| | n | right fold | left fold | `Text.concat` |
| --- | --- | --- | --- | --- |
| Checker, steps | 100 / 200 / 400 | 85,856 / 171,443 / 342,643 | 2.2 M / 8.8 M / 35.3 M | not run |
| `stitchwort run`, seconds | 20,000 / 40,000 / 80,000 | 6.2 / 20.7 / 72.0 | 5.5 / 19.0 / 73.0 | 1.3 / 1.2 / 1.3 |

In the checker the right fold is linear and the left fold is `220n²`, which is 44 steps
times the `5n²` characters the list model walks. On the runtime both folds grow about
3.5× per doubling (a constant second or so of start-up plus a quadratic term) and
`Text.concat` doesn't grow measurably. Wall-clock, one run each, on a machine running
other lanes: good for the shape, not the constants.

The same split exists for numbers: `Nat` is unary in its definitions and a machine
number at run time, and `Text.length` walks a list in the model and reads a field at run
time [checked]. 122 definitions are registered as built-ins
(`grep -c ': Def,' crates/core/src/registry.rs`) [measured].

### 2.3 Other facts the design rests on

- **Evaluation is strict.** `let` "evaluates its value once, strictly, before the body",
  and tests and `run --reference` use the same evaluator strictly (`docs/core.md`,
  "Evaluation") [checked]. There are no thunks and no memoised suspensions. `Stream` is
  built from functions (`rest: Unit → Stream.Cells a`, `std/Stream/Base.sw:17`), which
  recompute when called again [checked]. So lazy amortisation, the hard part of
  Danielsson's and Okasaki's analyses, does not arise.
- **Abilities are data in the kernel and not at run time.** An effectful function is a
  function into `Effect.Comp` trees, built by `crates/elab/src/effects.rs`; the runtime
  is "an erased IR and a machine that keeps its frames on the heap" (`docs/core.md`,
  "Abilities" and "Evaluation") [checked]. The cost of building and folding a tree is
  not the cost of the machine's handlers.
- **`f.induct` already walks every definition's equations.** `crates/elab/src/equations/`
  generates `f.eqK` and `f.induct` from the leaves of the definition's case tree, with
  one hypothesis per distinct recursive call, calls in scrutinees and conditions first,
  and reuses a `decreasing` definition's own measure (`docs/syntax.md`, "Functional
  induction") [checked]. A cost function needs the same walk.
- **`Map` has no balance proof.** `Map.Raw` is a weight-balanced tree carrying proofs
  that keys are ordered and stored sizes are right (`Map.Tree.Ordered`, `.Sized`). No
  theorem in `std/Map` mentions balance or height [measured by grep], though the file's
  doc says "Insertion, lookup and removal take O(log n) comparisons". (Since SW-5612,
  D3882: `Map.Raw` also carries `balanced: Map.Tree.Balanced tree`, and
  `Map.Raw.heightLog` proves height ≤ 3 · log2 (size + 1) + 2.)
- **The runtime already charges size-dependent costs to natives** in one place:
  `text_build_cost` charges a step per eight characters of an appended or joined text,
  in the counterexample search (`crates/rt/src/prims.rs:940`) [checked]. A cost table
  for natives has a precedent in the code.

## 3. Precedents

| System | What is counted | How a bound is stated | Tied to real execution? | Proof burden | Amortised |
| --- | --- | --- | --- | --- | --- |
| **Isabelle**, `time_fun` (Nipkow et al.) | 1 per call of a user-defined function; `+ - * div < ≤ = min max ∧ ∨` and numerals cost 0. `T_f` is generated from `f`'s definition; a function argument becomes a cost argument (`T_map T_f xs`) | Ordinary lemmas, usually exact or explicit: `T_append xs ys = length xs + 1`, `T_insort xs ≤ (length xs + 1)^2` | No. "Users of this running time framework need to ensure that 0-time functions are used only within the above restrictions" (bounded numbers, `=` only against constants) | Low: induction plus `auto` | By hand with a potential: `T_enq a q + Φ(enq a q) − Φ q ≤ 2` |
| **Agda**, Danielsson's `Thunk` (POPL 2008) | Ticks the author writes into the code, in a monad `Thunk n a` whose type carries `n` | In the function's type | No: "semiformal". Ticks aren't enforced; the paper says a modified type checker could enforce them | Dependent types throughout the program | Yes, lazy: `pay`; Hinze and Paterson's finger-tree deque operations |
| **Liquid Haskell**, RTick (POPL 2020) | Costs the author adds with `step`, in `Tick { tcost, tval }` | Refinement types: `tcost t == length xs` | No: "it is the user's responsibility to ensure that such annotations correctly model the intended usage". Soundness is proved relative to the annotations. Laziness is over-approximated (functions treated as running to completion) | Low: SMT, plus equational steps | Not checked |
| **CFML**, time credits (Charguéraud, Pottier; Guéneau) | "Each function call (or loop iteration) consumes $1", in separation logic over OCaml source | "there exists a cost function f ∈ O(log n) such that … runs in f(j − i) steps"; the cost function is synthesised during the proof | Tied to the OCaml source's semantics, not to the compiled code | High: interactive Coq | Yes: union-find's amortised bound (the α(n) statement itself I did not re-read) |
| **Iris** time credits (Mével, Jourdan, Pottier, ESOP 2019) | A "tick translation" inserts `tick ()` "in front of every operation" of the program | Hoare triples holding credits; time receipts give lower bounds | Yes, to the operational semantics of the translated program, machine-checked | High | Yes |
| **RaML** (Hoffmann, Das, Weng) | A chosen metric (time, allocations, energy) over OCaml | Inferred, no statement written: "multivariate resource polynomials", found by a linear-programming solver | To a cost semantics of its own | None: "fully automatic"; 411 functions, including higher-order ones | Yes (the method is automatic amortised resource analysis) |
| **calf** (Niu, Sterling, Grodin, Harper, POPL 2022) | Cost "as a computational effect" in a dependent type theory, with a noninterference property: results can't depend on cost | Theorems in Agda: Euclid's algorithm, sequential and parallel merge sort | No | High | Yes: batched queues by the physicist's method |
| **Coq**, McCarthy et al. (FLOPS 2016) | "a monad that counts abstract steps", in the function's type | In the type; 56 functions | Partly: the monad erases to the identity on extraction, so the analysed program is the one that runs | Medium | Not checked |
| **Lean**, CSLib `TimeM` | A cost the author accumulates beside the value | Theorems about `.time` | No: "Time annotations are trusted: The time field is NOT verified against actual cost" | Low to medium | Not checked |
| **Coq to λ-calculus**, Forster and Kunze (2019) | Steps of a call-by-value λ-calculus the Coq function is extracted to | Time bounds certified by a logical relation, with tactics | Yes: the bound is about the extracted term in a formal machine model | Medium (automated tactics) | No |

All cells [cited] except "Not checked". McCarthy et al. and the CFML union-find row rest
on search excerpts of their abstracts, not the papers. F* was not looked at.

What the table says:

- Nobody proves bounds about machine time. The strongest tie is to a formal semantics
  (Iris, Forster and Kunze); the common case is a count the reader must trust reflects
  the program (Isabelle, Lean, Liquid Haskell, Agda).
- There are three shapes: **derive** a cost function from the definition (Isabelle);
  **rewrite** the program into a cost monad or effect (Agda, Liquid Haskell, Lean, Coq,
  calf); or a **program logic** over the program's syntax (CFML, Iris). Automatic
  inference (RaML) sits on top of a cost semantics.
- What I told Matt held up, with one correction: the right fold is linear only in the
  list model (§2.2).

## 4. Why cost needs a mechanism at all

Inside the logic `List.reverse [1, 2, 3]` and `[3, 2, 1]` are the same value: conversion
identifies them. So no function `cost: List a → Nat` can tell how the list was made, and
"the cost of this expression" cannot be a statement about a value. Every design has to
attach cost somewhere else: to the definition (a second function, derived), to the
program text (rewritten into a monad), or to syntax (a program logic).

## 5. The options

**A. A derived `f.time`** (Isabelle's route). For `def f`, the elaborator generates
`def f.time` with the same parameters and the same case tree, each leaf replaced by `1 +`
the times of the calls made on the way to it, in evaluation order: arguments before the
call, the scrutinee before the arms, only the taken branch. A function parameter `g`
adds a parameter `gTime`. Bounds are theorems about `f.time`.

**B. A cost monad written by hand** (`Tick a`, as Liquid Haskell, Lean and Agda). Authors
write a second, monadic version of each function and prove it returns the same value.
Std would be written twice, and the cost is whatever the author typed.

**C. Cost as an ability.** `{Tick}` with a counting handler. It fits Stitchwort's
features, and calf shows the idea works. But every pure function becomes effectful, its
type changes, and proofs about it go through `Effect.Comp` trees. It is B with the
duplication moved into the types.

**D. A cost semantics the kernel knows**, or a program logic over quoted terms (CFML,
Iris). The only route to a statement about an operational semantics, and the only one
that would cover effects and handlers properly. It needs terms as data, a formal
evaluation relation and a logic over it: a project the size of the kernel spec, in the
kernel's trust base.

**E. Automatic inference** (RaML). Not an alternative to A but a later layer on it: a
tactic that finds and proves a polynomial bound on `f.time`.

| | A: derived `f.time` | B: hand monad | C: ability | D: cost semantics |
| --- | --- | --- | --- | --- |
| Can it make the logic unsound? | No: `f.time` is a definition the kernel checks | No | No | Yes, if the new rules are wrong |
| Can the cost be wrong? | Only by a translator bug, the same for every function; audited (§7) | Yes, per function, silently | Yes, per function | No, relative to the semantics |
| Drift from what runs | Calls match; natives need a table (§6.1) | Unbounded | Unbounded | Smallest |
| Proof burden | `f.time.induct` and arithmetic; value and cost separate | Value and cost entangled | Worst: through `Comp` | Highest |
| Code written twice | No | Yes | No, but every type changes | No |
| Effects | Not covered (§6.3) | Not covered | Covered in the tree model only | Covered |
| Higher-order | Cost parameters, as `T_map T_f` | Natural | Natural | Natural |
| Mutual and `decreasing` recursion | Same groups and measures as `f` (§6.3) | By hand | By hand | n/a |
| Kernel change | None | None | None | Large |

## 6. Recommendation: A, with a cost table for natives and an audit

### 6.1 The cost model

- **Unit:** one call of a definition, as in Isabelle. Constructors, pattern matching,
  `let` and field access are free: each is bounded work attached to some call. §2.1
  shows the evaluator's steps follow this count exactly up to a per-function constant
  [measured].
- **Natives:** each built-in whose runtime cost is not what its definition's would be
  gets a declared time function in std, in place of a derived one. Two candidate tables,
  and this is Matt's choice (D3873):
  - *The definitions' own costs.* `Text.append.time a b = a.length + 1`. Simple, and
    equal to what the checker does; says the right fold is linear, which is false of
    running programs.
  - *The runtime's costs* (recommended). `Text.append.time a b = a.length + b.length +
    1`, `Text.length.time = 1`, `Text.concat.time parts = total + count + 1`. Theorems
    then say what users will see.
- **Numbers:** arithmetic and comparison on `Nat` and `Int` cost 1, on the assumption
  that numbers fit in a few machine words. Isabelle makes the same assumption and words
  it the same way. A size-aware table (cost by digits) can replace it later without
  changing the mechanism.
- **Which backend:** the claim is an upper bound on calls, valid on every backend so
  long as the table is an upper bound for each one's natives. JavaScript engines may do
  better on text; that only makes the bound loose there [inferred, not checked]. The
  audit runs on the machine, which is what `stitchwort run` and `test` use.
- **Laziness:** none to model (§2.3).

### 6.2 How bounds are stated

- **Exact or explicit first.** Most pilot bounds are equations or simple inequalities
  (`= xs.length + 2`), as in Isabelle's library. They are the strongest statements and
  the easiest proofs.
- **Public bounds hide the constants:** `∃ c d, ∀ xs, f.time xs ≤ c * g xs + d`, proved
  by giving the explicit bound as witness. Over `Nat` the `+ d` makes "for large enough
  n" unnecessary. Constants then don't leak into callers, so std can change a helper
  without breaking them.
- **Several variables are written out,** not hidden in an `O`: `≤ c * (total parts +
  parts.length) + d`. Multivariate big-O has real pitfalls (Guéneau, Charguéraud and
  Pottier devote a paper to them and need filters to state it) [cited]; naming the
  measures avoids the question.
- **An `O` notation is optional sugar** for the one-variable case (`Cost.IsO f g`, with
  lemmas for sums, products and composition). Not needed for the pilot; D3874.
- **Composition** is by lemmas of two kinds, both ordinary: the callee's time
  (`List.map.time gTime xs = (xs.map gTime).sum + xs.length + 1`, Isabelle's `T_map`),
  and the size of the callee's result (`(revNaive xs).length = xs.length`), which the
  caller needs to bound the next call. Std already has most size lemmas.

### 6.3 Scope of the derivation

- **Generated for** a definition with no abilities whose calls are to definitions with a
  time function. Function parameters become cost parameters. A dictionary parameter
  (`Ord k`) is treated the same way: `Map.get.time` takes the cost of one comparison, so
  the theorem reads "at most c · log n comparisons", which is what the docs say today.
- **Mutual recursion:** `f.time` and `g.time` form the same group; each recurses exactly
  where its original does, so the same termination argument applies. `decreasing`
  definitions reuse the measure and decrease proofs, as `f.induct` does [inferred from
  `f.induct`'s design; the hard cases will be the ones `f.induct` already skips].
- **Not generated for** effectful definitions (the tree model isn't what runs, §2.3),
  and functions that return functions whose cost matters (the cost is latent in the
  closure). Naming `f.time` for one is an error with a note saying which, as a missing
  `f.induct` is today.
- **Amortised bounds** need no mechanism: a potential function and a theorem per
  operation, as Isabelle's queue. In scope later as std lemmas; they hold for
  single-threaded use only, the usual caveat for persistent structures.

### 6.4 Why not the others

B and C make authors write the cost, which is the failure mode Lean's docs warn about,
and double std or change every type. D is the only way to cover effects and to tie the
claim to a semantics, but it is a kernel-sized project whose benefit over A plus an
audit is a stronger footnote. If D is ever built, A's theorems stay true and useful.

## 7. Ties to reality: the audit

Two checks, both sampled, neither a proof:

1. **The translator, exactly.** A call counter in the reference evaluator's plain mode
   (`reference::set_plain`, every fold off) that adds the table's charge at each native.
   For sampled arguments, `f.time args` must equal the count from running `f args`: an
   equality, so one wrong `+ 1` in the translation fails it. This is a differential test
   of the kind the evaluators already have, run over std by the rolling check.
2. **The table, by growth.** For each native in the table, machine instructions
   (`stitchwort_rt::machine::instructions_executed`, deterministic) at doubling sizes,
   divided by the declared time, must stay under a fixed ratio. This is the check that
   would have caught "append costs only its left argument".

Measured today by hand for one std function (§2.1): `List.reverse`'s steps are `34 ·
time + 118` at every size tried.

## 8. The pilot

Statements [sketch], under the recommended runtime table:

```
theorem List.reverseOnto.timeIs ∀ (xs acc: List a): List.reverseOnto.time xs acc = xs.length + 1
theorem List.reverse.timeIs ∀ (xs: List a): List.reverse.time xs = xs.length + 2
theorem revNaive.timeIs ∀ (xs: List Nat):
    2 * revNaive.time xs = xs.length * xs.length + 3 * xs.length + 2

theorem Text.concat.timeIs ∀ (parts: List Text):
    Text.concat.time parts = Text.totalLength parts + parts.length + 1
theorem concatRight.timeAtMost: ∃ (c d: Nat) => ∀ (parts: List Text) =>
    concatRight.time parts ≤ c * (parts.length + 1) * (Text.totalLength parts + 1) + d
theorem concatRight.timeQuadratic ∀ (n: Nat):
    5 * n * n ≤ concatRight.time (List.replicate n "abcdefghij")
```

With the definitions' own costs instead, `concatRight.time parts = Text.totalLength parts
+ 2 * parts.length + 1` (linear) and the left fold has the quadratic lower bound: the two
tables give opposite theorems for Matt's example.

- **List pair:** two inductions of a few lines for the accumulator version; for the naive
  one, `List.append.time xs ys = xs.length + 1`, a length lemma and one induction with a
  nonlinear step. About 40 proof lines in all [estimated, from `countAboveLe`-style
  proofs in `docs/syntax.md` at 4 to 6 lines each]. The nonlinear arithmetic is the
  risk: I did not check what `arithmetic` does with `n * n`.
- **Text:** about 40 more, mostly sums over the parts.
- **Map:** `Map.Tree.get.time compareTime tree key ≤ (compareTime + 1) * (height tree +
  1)` is a short induction. `height tree ≤ c * log₂ (size + 1)` is not: it needs a
  balance invariant kept by insert, remove and the rotations, which std does not have
  (§2.3), and a `Nat.log2`, which I did not find. `Raw.sw` spends about 900 lines on
  order and size; balance is likely as much again [estimated]. This is the pilot's
  expensive item and it is worth having for its own sake: today the O(log n) in Map's
  doc rests on nothing.

## 9. Staging

Estimates in agent time, from similar closed lanes (`f.induct` for guarded arms, SW-5492,
32 min on Opus; refold-proofs stage 1, SW-4986, 39 min; std lemma lanes on Sonnet,
10 to 25 min) [estimated].

| Stage | What | Model | Estimate |
| --- | --- | --- | --- |
| 0 | Hand pilot: write `revNaive.time`, `reverse.time`, the two text folds' time functions as plain definitions in an example file, prove §8's list and text statements, record proof lines and friction | Sonnet | 45 min |
| 1 | Call counter in the plain reference evaluator, and the audit test over the hand-written time functions | Opus | 40 min |
| 2 | Derive `f.time` for pure definitions with first-order calls (structural, `decreasing`, mutual); docs; the hand pilot switches to the derived ones | Opus | 2 lanes, 45 min each |
| 3 | Function and dictionary parameters; `List.map`, `filter`, `foldl` time lemmas | Opus, then Sonnet | 45 + 30 min |
| 4 | The natives' table, with the growth audit | Sonnet | 2 lanes, 30 min each |
| 5 | Bounds across std's list and text functions, replacing doc claims with links to theorems | Sonnet | many small lanes |
| 6 | `Map`: balance invariant, height bound, logarithmic bounds. **Balance and height done** (SW-5612, D3882, 2 Dec 2026): `Map.Raw`'s field `balanced`, kept by every operation, and `Map.Raw.heightLog`, height ≤ 3 · log2 (size + 1) + 2, in about 520 lines (one lane, not the 900 of §8's estimate). The logarithmic time bounds follow in the AoC bounds chain (L4, L9) | Opus | 3 to 5 lanes |

Stage 0 comes first on purpose. Walk and `byFacts` both saved far less than their
sketches predicted; here the prediction to test is "about 80 proof lines for §8's list
and text statements, no new tactic needed". If the pilot needs much more, or stalls on
nonlinear arithmetic, that is the finding, and stages 2 onward wait.

**Stage 1, done (SW-5563).** `reference::count_calls` counts the calls an evaluation on
the reference evaluator makes, in §6.1's unit: one per definition applied to all its
arguments that computes; a native counts one whatever its definition does (today only
the number natives are natives to the counter); a lifted helper (`.%` in its name) is
part of its caller's call; a definition with no parameters is a value; a proof is never
computed. The audit (`crates/driver/tests/proofs/cost_audit.rs`, list `PAIRS`) runs each
function on the plain evaluator at sizes 0, 1, 2, 5 and 20, its arguments computed
first and uncounted, and checks the count equals the time function [measured]:
`revNaiveTime`, `reverseTime`, `reverseOntoTime` and `appendTime` match exactly at every
size (231 calls for `revNaive` at 20). The text folds are left to stage 4: their time
functions charge `++` the runtime's cost, while the counter sees `Text.append` computed
by its definition (`Text.toList` twice and a `List.append` walk), so at 20 parts it
counts 301 calls for `concatRight` against 2,141 claimed, and 2,041 for the left fold
against 2,181. An off-by-one `revNaiveTime` fails the audit (the negative test). Stage 2
builds the pair list from the derived `f.time`s and the arguments from the parameters'
types; `audit` takes any session and list.

**Stage 2, done (SW-5564).** `f.time` is derived from the kernel's checked body
(`crates/elab/src/time.rs`): `f`'s case tree, each leaf `1 +` the times of the calls on
the path, `f`'s group mirrored as a group so the kernel's termination check accepts it
as it accepts `f`. It is made when a declaration names it (before that declaration is
checked), then kept in scope; a session that names none pays nothing (`check --std
--no-cache List` 4.73 s before, 4.81 s after, and the pilot 2.46 s and 2.34 s, within
noise) [measured]. Two counter changes go with it, so the two agree: a `decreasing`
definition is counted as it runs, one call per step (the counter runs its step body;
the derivation charges `f.%step` and gives its `%rec` a cost parameter), and types and
type formers are free (the checker computes them, a program never does). A function
parameter gets a cost parameter, last, but a program may only name `f.time` for a
first-order `f`; what `f` calls may be higher-order where `f` passes lambdas (`if h:`
is `Decidable.elim` with two). The audit (pilot lists, the text folds by their
definitions, and `decreasing`, mutual, `let` and `if` shapes) matches at every size.

**Stage 2 follow-up (SW-5580, SW-5581): costs are what the runtimes charge** (D3873,
applied by the orchestrator). Three places where the counter, the derivation or a
reader disagreed (docs/reviews/SW-5564-time-review.md, findings 1 to 3) now follow the
runtimes [measured by the audit's new shapes]:

- *Constants* are computed once by every runtime: the machine computes one at its
  first use and keeps it (`crates/rt/src/machine.rs`, `Instr::Global` and
  `Ret::Const`), native code does the same (`crates/native/src/n1.rs`, `global`), and
  JavaScript computes it when the module loads (`Convention::Value`,
  `crates/js/src/codegen.rs`; a case tree or a mutual member is a thunk run per use,
  an exception rare enough to leave). So a use costs nothing and computing it is
  outside every `f.time`; the counter now computes a constant's value uncounted.
  `useFive n := add five (add five n)`, with `five := add 2 3`: 5, was counted 9.
- *Proof arguments* are erased: the counter computes an argument for a proof parameter,
  and any application of a proof, uncounted, and the derivation skips arguments in
  proof positions. `withProof n := needsProof (double n) (Nat.leAddRight (double n) 1)`:
  4, was counted 6.
- *An `if`* is a branch on its test: the JavaScript backend compiles
  `Bool.ifThenElse` and `Decidable.elim` as conditionals (`Gen::conditional`,
  `crates/js/src/expr.rs`) and inlines a decision that builds its record
  (`unfolds_decision`); the machine lowers `Bool.ifThenElse` to `Expr::If`
  (`crates/rt/src/lower.rs`, `if_`) and its optimiser inlines `Decidable.holds`,
  `Nat.decLessThan` and `Decidable.elim`, storing a decision as its test
  (`crates/rt/src/opt.rs`, module doc). So that glue (`Env::is_if_glue`) is no call:
  `if b then 1 else 2` costs 1 (was 2), `if n < 3 then 1 else 2` 2 (was 5: `elim`,
  `decLessEq`, `holds` and `leq`), `n == 0` 2 (was 4), and `keepSmall` on five small
  numbers 11 (was 26). A `match` on a `Bool` and the `if` making the same choice
  both cost 1.

**Stage 3, done (SW-5565): higher-order time functions and public bounds** (D3876).

- *The shape.* `f.time` takes `f`'s parameters, then a cost parameter `pTime` for each
  function parameter `p`, in order: `pTime` takes `p`'s parameters and gives what one
  call of `p` costs. `List.map.time xs f fTime = xs.sumBy fTime + xs.length + 1`
  (`List.mapTimeIs`). The costs come last, not beside each `p`, so `f.time`'s leading
  arguments are `f`'s and a call reads as `f`'s call plus costs; one cost per function
  parameter, rather than a single cost for all, because the costs of `map`'s `f` and a
  fold's step differ. A caller's lambda becomes a lambda returning its body's cost; its
  own function parameter passes its cost parameter. A cost given is an assumption the
  theorem states (`fTime := x => k` in a bound), not something checked against `f`;
  `f.time` with `f` given as `g` and `gTime` given as `g.time` is the composed count.
- *Effect rows.* `List.map`, `filter` and `foldLeft` are effect-polymorphic (`f: a → {e}
  b`). Their time is taken in a pure use, as the runtimes specialise them at the empty
  row (`crates/rt/src/specialise.rs`): the row parameters are the empty row and the
  divergence indices `Total` in the time function's body and cost types, and the row
  eliminators (`bindIn`, `bindDv`, `doneIn`, `liftIn` and the like, `Env::row_glue`)
  are no calls, in the derivation and the counter alike. A definition that performs
  abilities (a row with abilities in it) is still `E-NO-TIME`. Std lemmas:
  `List.mapTimeIs`, `List.mapTimeConstant`, `List.filterTimeIs`, `List.filterStepTimeIs`,
  `List.foldLeftTimeAtMost`, `List.foldLeftTimeConstant`, and the uniform bound
  `List.mapTimeBound: List.map.time ∈ O(xs.sumBy fTime + n)` (`std/List/Time.sw`). An
  eliminator is free only applied to exactly its parameters at the empty row and
  `Total` (otherwise the derivation refuses it), and `lowerIn`, which is `runPure` at
  the empty row, stays a call. Where a runtime can't specialise a definition it runs
  the generic code, a constant factor more calls: `O` bounds hold there, exact counts
  are the specialised code's. The audit's
  new shapes (map, filter and fold with lambdas, a higher-order `twice` with a lambda,
  and `List.map` and `twice` given a named function and its cost) match at every size.
- *Public bounds.* `Cost.O g t := ∃ c d, ∀ x, t x ≤ c * g x + d` (`std/Cost/Cost.sw`).
  `theorem T: f.time ∈ O(g) where n := xs.length` elaborates to `Cost.O (args => let n
  := xs.length; g) (args => f.time args)`, several parameters as nested pairs, a size
  named like a parameter fixing it, implicit parameters outside the constants, and an
  effect row fixed to the empty one. Lemmas: `ofLe`, `ofPointwise`, `refl`, `const`,
  `trans` (inclusion), `linearInSquare`, `mono`, `add`, `addSum`, `addMax`, `scale`,
  `unscale`, `compose` and `comp` (monotone size maps), with `Nat.log2` and
  `Nat.log2Mono` for `n log n`. Hover and `stitchwort doc` show "time O(n * n), n =
  xs.length, proved". The pilot proves `revNaive.time ∈ O(n * n)`, `List.reverse.time
  ∈ O(n)` and `List.map.time ∈ O(n)` with a constant-cost function.

**Stage 4, started (SW-5892): trusted times for the runtime natives** (D3873;
docs/proposals/array-costs.md stage 1). `@[nativeTime "f"]` on a std definition makes
it `f.time`, unproved, for a definition the runtimes replace with a native
(`registry::RUNTIME_NATIVE_DEFS`; elsewhere `E-ATTRIBUTE`). `Walk::callee` charges the
entry without walking the definition, and the counter charges the same table
(`reference::count_calls_charging`), so the audit stays an equality. `Array`'s reads
and `size` cost 1, `replicate count` costs `count + 1`, and `set`, `push` and `pop`
cost `size + 1` until D3949 settles last-use charging; building an array from its
list and reading `toList` cost the list's length plus 1 in both. Text and number
entries (SW-5566, SW-5588) and the growth audit on the machine (§7 check 2) are still
to come.

## 10. Questions for Matt

**D3872: build cost bounds by deriving `f.time`, starting with the hand pilot?**
*The problem:* complexity claims in std are comments. *The change:* stage 0 now (a
Sonnet lane, about 45 min); stages 1 to 4 only if the pilot's proofs come out near the
predicted size. Pure functions only: effects, and anything about seconds, are out of
scope. *What it should do:* three proved bounds on real std functions within a day, and
a measured answer to "how hard are these proofs". **[rec: yes]**

**D3873: do the theorems describe the runtime, or the definitions?**
*The problem:* for built-ins the two differ, and for Matt's example they give opposite
answers (§2.2, §8). *The change:* std declares each native's cost as the runtime's, and
an audit compares the table with machine instruction counts. *What it should do:* a
theorem saying "linear" means a running program is linear, up to the audit; the price
is a hand-written table of perhaps 30 to 50 entries that are trusted and tested, not
proved [estimated: 122 built-ins, most constant-cost]. **[rec: the runtime]**

**D3874: how should a bound read in docs and statements?**
*The problem:* "O(n)" is what people expect to read, but its several-variable form is
subtle and the constants-hidden form is weaker than what we can prove. *The change:*
exact bounds where they exist, `∃ c d` with the measures named for public statements,
and no `O` notation until a case needs it. *What it should do:* every bound says
precisely what it bounds by, and `doc` can print it under the function. **[rec: explicit
bounds, no `O` yet]**

## Findings to file

- `a ++ b` in a loop on the runtime: 200 KB built from 10-character parts takes about
  5 s, 800 KB about 70 s, by either fold (§2.2). Quadratic is expected of a flat buffer;
  the constant looks high for a copy and may be worth a profile. `Text.concat` is the
  fix for users, and a lint could suggest it.
- `Map`'s doc claims O(log n) with no balance theorem behind it (§2.3). Fixed by SW-5612
  (D3882): balance is a field of `Map.Raw` and `Map.Raw.heightLog` bounds the height.
- No CLI command prints the steps an evaluation took; `check --timings` with
  `STITCHWORT_STEP_PHASES=1` on a `byComputing` theorem was the workaround.

## Sources

Fetched 2 December 2026.

- Isabelle: `src/HOL/Library/Time_Commands.thy` and `Time_Functions.thy`
  (github.com/isabelle-prover/mirror-isabelle, master); the HOL-Data_Structures session
  document (isabelle.in.tum.de/dist/library/HOL/HOL-Data_Structures/document.pdf) for
  `T_insort` and the queue's amortised lemmas.
- Danielsson, "Lightweight Semiformal Time Complexity Analysis for Purely Functional
  Data Structures", POPL 2008: cse.chalmers.se/~nad/publications/danielsson-popl2008.pdf
- Handley, Vazou and Hutton, "Liquidate Your Assets", POPL 2020: the draft at
  wg28-2019.mpi-sws.org (1558519361-paper.pdf).
- Guéneau, Charguéraud and Pottier, "A Fistful of Dollars", ESOP 2018: slides at
  gallium.inria.fr/~fpottier/slides/gueneau-2018-esop.pdf. Charguéraud and Pottier's
  union-find paper (J. Automated Reasoning, doi 10.1007/s10817-017-9431-7): search
  excerpts only.
- Mével, Jourdan and Pottier, "Time Credits and Time Receipts in Iris", ESOP 2019:
  cambium.inria.fr/~fpottier/publis/mevel-jourdan-pottier-time-in-iris-2019.pdf
- Hoffmann, Das and Weng, "Towards Automatic Resource Bound Analysis for OCaml":
  arxiv.org/abs/1611.00692; raml.co
- Niu, Sterling, Grodin and Harper, "A Cost-Aware Logical Framework":
  arxiv.org/abs/2107.04663
- McCarthy, Fetscher, New, Feltey and Findler, "A Coq Library for Internal Verification
  of Running-Times", FLOPS 2016: search excerpts of the abstract only.
- CSLib `Cslib.Algorithms.Lean.TimeM` documentation:
  shreyas4991.github.io/Algolean/docs/Cslib/Algorithms/Lean/TimeM.html
- Forster and Kunze, "A certifying extraction with time bounds from Coq to call-by-value
  λ-calculus": arxiv.org/abs/1904.11818
