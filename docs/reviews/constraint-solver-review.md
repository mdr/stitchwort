# Review: the constraint solver in `Aoc.Common`

A paper review by Fable, 6 Dec 2026, of the first constraint-values prototype of
`aoc/src/Aoc/Common/Constraints.sw` (the version with `Domains = Map v (Set d)`,
`narrow: Domains → Option Domains` and fuel counters). Nothing was run. The
restructure that followed is described at the end.

## Verdict

Not yet sufficient as the base, but the core idea is right and the gap is small.
A constraint as an open record (scope, a checkable meaning, a narrowing
function), with a generic solver alternating narrowing and branching on
persistent state, is the shape Gecode, FaCiLe and the Coq-verified solver of
Carlier, Dubois and Gotlieb share. What was wrong: lazy domains leaked into every
constraint, constraints rewrote the domain map freely (so "only removes" was a
per-constraint obligation, which `is` broke), and four paths gave wrong answers
silently. The fix is one change of interface: constraints read an abstract store
and return what to remove.

## Change now

- **A. Constraints saw the representation.** "Missing from the map means any
  value" forced every `narrow` to case-split, made `link` take `values`, made
  `allDifferent` skip un-narrowed variables, and made branching prefer a narrowed
  variable with 50 candidates over an un-narrowed one with 3. A store exposing
  only `candidates`, `value` and removal keeps laziness private.
- **B. `narrow` should return prunings,** which the solver applies. Then
  contraction holds by construction and is proved once; `is` could insert a value
  outside the variable's values. Gecode lists "contracting" as a propagator
  obligation and notes its modification operations satisfy it naturally.
- **C. The contract.** "Never remove a value some satisfying assignment uses" is
  too strong (`allDifferent` could remove nothing). The right one is relative to
  the store: every assignment within the store that satisfies `holds` stays within
  it after narrowing (Gecode's "correct"; the Coq solver's filtering
  completeness). Add that `holds` reads only `scope`. Keep the check of every
  `holds` at the leaves: soundness then needs no assumption about constraints.
- **D. Four silent wrong answers:** `solutions` truncated at `rounds²` (ten free
  bits have 1,024 solutions, the cap was 961); `link` lost solutions for an
  asymmetric relation; a constraint on an undeclared variable exhausted the depth
  fuel, read as "no solutions"; `solutionsUpTo 0` returned a solution.
- **E. Fuel to a real measure.** With removal-only narrowing, the total candidate
  count decreases; narrowing repeats while it shrinks, and search uses a measure
  too. Exhaustion must never look like "no solutions".
- **F. The settled-partner rule** is forward checking (Gecode's `IPL_VAL`), a
  legitimate strength, but was applied by map membership. Make it a named
  strength or a second constructor.

## Change when needed

A worklist (needs B's changed variables and `scope` as a law); an incremental and
a matching-based `allDifferent`; `link` from a partner function (`d → Set d`);
search through `Each` (needs a first-n handler std lacks); interval domains,
optimisation, branching order; folding `Elimination.assign` in.

## Fine as is

Constraint as a record value; persistent maps for backtracking (MCP's "copying",
no trail); the leaf check; first-fail branching; one value type per problem; the
result forms all, first n and only, with `solutionsUpTo n` specified as
`solutions.take n`; unproved constraints being constructible, with the laws as a
separate predicate.

## Theorems to aim at

```
def Constraint.Lawful (c: Constraint v d): Prop :=
  (holds reads only scope)
  ∧ (∀ store a, a.Within store → c.holds a = True → ∀ p ∈ c.narrow store, p.Allows a)
  ∧ (every pruning names a variable in scope)

theorem solutionsSound:    a ∈ problem.solutions → problem.Solution a     -- no hypothesis
theorem solutionsComplete: (∀ c ∈ problem.constraints, c.Lawful)
                             → problem.Solution a → a ∈ problem.solutions
theorem solutionsDistinct: problem.solutions.Distinct
theorem solutionsUpToTake: problem.solutionsUpTo n = problem.solutions.take n
```

The proof splits as the Coq work's does: applying a pruning keeps solutions
(once), each constructor is lawful (short, per constraint), and branching covers
every candidate.

## Sources

Verified by reading:
[Modeling and Programming with Gecode](https://www.gecode.org/doc-latest/MPG.pdf)
§23.8–23.9, Tip 9.1 and `IPL_VAL`;
[Dubois and Gotlieb, JFPC 2013](https://cedric.cnam.fr/fichiers/art_2847.pdf),
the authors' summary of the FM 2012 verified solver;
[Dubois, arXiv 2009.00583](https://ar5iv.labs.arxiv.org/html/2009.00583);
[Monadic Constraint Programming, JFP 2009](https://people.eng.unimelb.edu.au/pstuckey/papers/jfp09.pdf);
[Holmes](https://hackage.haskell.org/package/holmes);
[FaCiLe `Cstr`](https://ocaml.org/p/facile/latest/doc/Facile/Cstr/index.html)
(signature only). Not verified: the FM 2012 paper itself
([HAL](https://hal.archives-ouvertes.fr/hal-01126135)), Schulte and Stuckey's
propagator definitions ([cs/0611009](https://arxiv.org/abs/cs/0611009)), Schulte
and Tack's weakly monotonic propagators. The store-and-prunings interface, the
`Lawful` predicate, the measures and the priorities are the reviewer's judgement.

## What changed

All of "Change now", in one restructure: a `Store` read through `candidates`,
`count` and `value`, changed only by `Remove` and `KeepOnly` prunings; `Problem.values`
as sets; `propagate` decreasing on the store's candidate count and `search` on the
variables not yet branched on, with no fuel; `link` as forward checking with
either argument order, and `linkFully` for arc consistency; `is` as a pruning, so
it can't leave a variable's values; a constraint on an undeclared variable never
holds; each of the four wrong answers has a test.

# Follow-up: performance (Fable, 6 Dec 2026)

After the restructure, day 6 took 12.5 s (the prototype 1.5 s, `layOut` 0.45 s).

**Diagnosis**, confirmed by the profile's counts: every pass, `allDifferent`
removed every settled position from every unsettled light, again. The useful work
is about 1.4 million removals (each settled position from each light, once); the
solver did 16.65 million, about three quarters of the run. Smaller costs that
matter once that goes: `KeepOnly`'s first use on a light scans its whole domain;
`Store.value` on an `Excluding` variable with one candidate left computes a set
difference each call; branching uses `KeepOnly (== value)`. Iterating the smaller
set in `Remove` is only a constant factor.

**Recommendation**, the standard design (Gecode's propagation conditions and
advisors, Choco's `propagate(varIdx, mask)`, FaCiLe's wake-up events): tell each
constraint which of its variables changed since it last ran, let it say which
changes wake it (`WhenSettled`, `WhenNarrowed`), and run a queue, narrowest scope
first, instead of passes. After branching, only the branched variable's watchers
run. Constraints stay stateless values.

**Proofs**: the law gains "for any changed set" and no new obligation; the changed
set, `wake` and the order decide only how much is pruned. Soundness is the leaf
check, unchanged. Completeness never needed a fixpoint: each pruning keeps every
solution, branching tries every candidate. Termination is the pair (store size,
queue size). Don't prove the queue reaches the passes' fixpoint; Gecode calls its
order "a suggestion and not a requirement".

**Rejected**: a worklist alone (`allDifferent` watches every light); per-constraint
state (needs an invariant in each constraint's contract; add it when a
matching-based `allDifferent` needs it); constraints returning successors;
value-level deltas (AC-5); restoring "skip lights not yet narrowed" (the leak);
sharing removed sets between lights, the only route to `layOut`'s speed, which
shapes the store around one puzzle.

**Estimates** (not measured): change sets 2–3 s; plus the queue 1.2–2 s; plus a
set-based `Keep` pruning and `link` from a partner function 1–1.5 s.

**Order**: change sets and queue together; then `Keep` with `link` from neighbours
(also for `is` and branching); then turning `Excluding` into `Within` once most
values are gone. Later: "done, don't wake me", per-constraint state, value deltas.

Sources verified: [Gecode MPG](https://www.gecode.org/doc-latest/MPG.pdf)
(propagation conditions, queues, advisors ch. 27); [Schulte and Stuckey, Efficient
Constraint Propagation Engines](https://arxiv.org/abs/cs/0611009) (correctness, event
sets §5, arity-ordered queues §6.2). From search snippets only: AC-5, FaCiLe's
events, Choco's propagator API.

# Third review: swapping the solver into day 6 (Fable, 6 Dec 2026)

A paper review of `Constraints.sw` at e19de1a5a and day 6's proofs, on whether
the solver should replace `layOut`. Nothing was run; the figures are read from a
profile or estimated.

**Verdict: don't swap.** Keep `layOut` as the proved solution. Part 1's four
theorems (`part1Sound`, `part1Correct`, `part1Complete`, `part1Unique`) and part
2's all lean on `layOut`: three of the four rest on its being forced
(`layOutForced`, through `Walk.sw`, `Rows.sw` and `Forcing.sw`). On the solver
they would rest on its completeness, which isn't proved. Part 2 calls `layOut` as
well. The solver was about 8× slower (3.6 s against 0.45 s), could branch
exponentially on a wiring that isn't a grid, and can only say "no layout" where
`layOut` says where it failed; three tests pin those messages.

**Options**

| Option | Proof cost | Weakens anything? | View |
|---|---|---|---|
| A. Solver as a second solution beside `layOut`, with a soundness theorem and the agreement test | about 100–200 lines | No | Recommended |
| B. Solver searches, `checkFits` checks, theorems rest on the check | soundness free | Yes: loses `part1Correct` and `part1Complete` | Matt's decision; recommends no |
| C. Solver as the solution, `layOut` only as a test oracle | as B | as B | No |
| D. Full swap at equal strength | 1,500–2,500 generic lines plus 500–900 in the day | No | Only after the solver is proved for its own sake |

**Proofs.** Soundness is nearly free: `part1Sound` rests on `checkFits`, not
`layOut`. Full strength needs, in `Aoc.Common.Proofs`, that each pruning keeps
the assignments it allows, that `propagate` and `search` keep every solution,
`Lawful` for `is`, `neighbours` and `allDifferent`, and "holds reads only
scope"; and in the day, that the arrangement satisfies the constraints and that
a solution fits the wiring (or a check-only `fitsWiring` constraint). Uniqueness
can't come from the solver: "propagation settles everything" is a fact about one
run, so the forcing proofs stay either way.

**Performance**, from the profile's call counts:
- `allDifferent` emits a `Remove` for all 1,681 lights each time it runs: about
  2.8 million (light, position) pairs, each tested twice (`values.any (admits …)`,
  then the filter).
- Each light's removed set is rebuilt by `removed.union newly` every time: most
  of `merge`, `buildFuel`, `joinBuilt` and `toListOnto`.
- The previous step's switch to explicit candidates cost about what it saved.
- Not the cause: the agenda's changed sets (about 10,000 adds), and the map and
  bag `allDifferent` builds per run.
- The 3.6 s includes a `layOut` run, since the test compares the two.

Ranked changes: measure the solver alone; stop removing settled values from
lights they can't affect, either with a pairwise `Constraint.different` between
lights sharing a wired neighbour (about 6,500), `allDifferent` kept only as a
check, or with a store index from value to the variables holding it (estimate
0.6–1.2 s, about 50% confidence); a single pass in `Remove`, resolving the
variable's domain once per pruning (15–25% alone); in std, `fromSorted` counting
once and an early-exit `Set.any` and `Set.all` (both since done, SW-6201).

**Before any swap:** the proofs above; a result that tells "no solution" from
"several" (`Problem.only` merges them); converting the solver's map to `Layout`;
tabulating `Problem.values`, called in hot loops; nesting or hiding `Key`,
`Watcher`, `Network`, `Agenda` and `Wake`; names that say `Keep` takes a set and
`KeepOnly` a test; and a message of its own for a light with more than four
wires, which today silently gets no positions. No wrong answers were found.

**Order:** option A; then performance (measurement, `different` or the index,
single-pass `Remove`); then prove the solver as a generic lane, with Sudoku or
queens as the first client; only then revisit the swap.

# Design: unbounded domains and equations (Fable, 7 Dec 2026)

A paper design for AoC 2026 day 7 part 2, whose locations are described by
equations ("at", "offset from", "between") that must be read in either
direction, over unbounded integer coordinates. Nothing was run, and the input
wasn't read.

**Domains.** `Problem.values: v → Values d`, with `Values d = Among (candidates:
Set d) | Unrestricted`. `Domain` keeps `Within` and `Excluding`, read against
the declared values: `Excluding` already means "all but these", so an
unbounded variable needs no new domain form. `Store.count` and
`Store.candidates` return `Option` (`None` while unbounded); `Store.allows`
(today's private `admits`) becomes public, as the meaning of "an assignment
within the store". On an unbounded variable, `Keep` gives `Within`, `Remove`
records the values in `Excluding`, and `KeepWhere` does nothing, which is
sound, since a pruning permits removal rather than requiring it.

**Equations.** One general constructor:

```
--| One way to solve an equation: `target` from the values of `sources`; `None` when no value fits.
type Deduction (v d: Type) = { target: v, sources: List v, value: List d → Option d }
def Constraint.equation (deductions: List (Deduction v d)): Constraint v d
```

It wakes when settled; `narrow` keeps `target`'s deduced value once all its
sources are settled, or empties it on `None`. `holds` is derived from the
deductions, so every equation is lawful by construction. An offset has two
deductions; a midpoint three, the middle one partial (halving).

**Termination.** Search's measure (the pending set) is unaffected. Propagation's
becomes the triple (unbounded variables, finite candidate count, queue size),
which needs `decreasing` to take triples; requested from the orchestrator.
"Narrowed" means the measure fell, and a pass that records removals without
narrowing passes its store on.

**Results.** `solutions`, `solutionsUpTo` and `only` say whether search finished:
`Complete`, or `Unbounded` with the variables that had no finite candidates and
the solutions found so far, so an unfinished search never reads as "no
solution". A new query, `Problem.deduce`, propagates and gives `Deduced (known)`,
the variables propagation settled, or `Conflict (variable) (constraint)`. Later
theorems: `deduceForced` (every solution agrees with `known`) and
`deduceConflict` (no solution), both from "propagation keeps every solution".
It finds what solving one unknown at a time finds; equations that only settle
together need elimination, a separate tool, later if a puzzle needs it.

**Literature.** MiniZinc allows unbounded `var int` and leaves it to the backend;
Gecode, CP-SAT and Choco require bounds, for machine integers and interval
reasoning, neither of which applies here. The design follows Radul and
Sussman's propagator model: cells start with nothing, a multi-way constraint is
a forward propagator plus inverses, and unequal values are a contradiction
(surviving one takes truth maintenance).

**Decisions (Matt, 7 Dec 2026):**
1. Extend the solver now; elimination later as a separate tool if needed.
2. Conflicts are global: `deduce` fails with the variable and constraint, and
   the day decides what to do.
3. A non-whole midpoint is a mistake: a conflict, as in part 1.
4. Search reports `Unbounded` explicitly (the name chosen over "stuck").
5. Names: `Values` with `Among` and `Unrestricted` (not `Any`), `Deduction`,
   `Constraint.equation`, `deduce` with `Deduced` and `Conflict`, `Complete`
   and `Unbounded`.
6. `decreasing` extended to triples, not a nested loop within pairs.

Sources: [MiniZinc spec](https://docs.minizinc.dev/en/stable/spec.html),
[Gecode `Int::Limits`](https://www.gecode.org/doc-latest/reference/namespaceGecode_1_1Int_1_1Limits.html),
[CP-SAT integer arithmetic](https://raw.githubusercontent.com/google/or-tools/stable/ortools/sat/docs/integer_arithmetic.md),
[Choco variables](https://choco-solver.org/docs/modeling/variables/),
[Revised Report on the Propagator Model](https://groups.csail.mit.edu/mac/users/gjs/propagators/).

**Meaning and propagation separated (Matt, 7 Dec 2026).** A constraint is its
meaning, `scope` and `holds`, which alone decide what a solution is, plus a
list of `Propagator`s, each a `wake` and a `narrow`. The solver queues
propagators, not constraints, and the law "keep every assignment within the
store that satisfies `holds`" is stated per propagator. No propagators means
only checked at the leaves (`checkOnly`). `link` takes its propagators as an
argument: `Constraint.link a b related [Propagator.forward]`, with
`Propagator.full` (arc consistency) and `Propagator.byNeighbours neighboursOf`
(sound when the relation holds only between neighbours) the alternatives,
replacing `linkFully` and `neighbours`.

**Implementation calls (made in building it, 7 Dec 2026):**
- On a variable with no finite candidates only `Keep` narrows: `Remove` and
  `KeepWhere` leave it as it is, which is sound, rather than `Remove`
  recording exclusions as the design had it. So a store changes only when
  the measure falls, and propagation's triple is `(store.unbounded,
  store.size, queue size)` with no measure-neutral step.
- Propagators watch their constraint's whole scope; an equation is one
  propagator running every deduction whose sources are settled.
- `deduce` returns `Inference`: `Deduced` or `Conflict`, the conflict naming
  the constraint by its place in the problem.
- Search returns `Completeness`: `Complete result` or `Unbounded variables
  found`; `only` gives `Complete (SeveralSolutions …)` once two are found,
  even if search didn't finish.

# Design: solving equations together (Fable, 7 Dec 2026)

A paper design, after day 7 part 2 showed local propagation isn't enough. Nothing
was run and no answer was computed.

**The problem.** `deduce` solves one unknown at a time. In day 7 part 2, X's
connected part of the input has 791 locations and 677 independent equations
(68 "at", 321 midpoints). X is fixed by the system as a whole, but by no chain of
one-unknown steps: propagation settles 293 of the 936 locations, and X isn't
one of them. Separately, instruction 749 (`CGRSFQ is between VQSGGM and HS`)
has a half-point midpoint. CGRSFQ appears nowhere else, but all three names
are in X's part of the input, and the conflict fails the whole `deduce`.

**Three layers; the solver core doesn't change.**
1. `Aoc.Common.Linear`, a pure module. An equation is data,
   `LinearEquation v d = { terms: Map v <coefficient>, constant: d }`, meaning
   Σ coefficient·variable = constant. `eliminate` takes equations and returns
   reduced rows. It knows nothing of the solver and is proved on its own.
2. `Constraint.linear equation`, one per instruction. `holds` is the equation;
   its propagator is today's one-unknown rule, derived from the coefficients
   rather than hand-written `Deduction`s. `Constraint.equation` stays for
   non-linear equations.
3. `Constraint.linearSystem equations`, a global constraint like
   `allDifferent`. `holds` is "all hold". Its propagator puts in the settled
   values, eliminates, and emits `Keep x {value}` for every row left with one
   variable (`Keep x {}` when none fits). It wakes `WhenSettled`.

Day 7 states both: the per-instruction constraints are cheap and name the
instruction in a conflict; the system adds strength.

**Why it stays open.** Other global constraints use the same slot as
`allDifferent`. Bounds and inequalities are a different growth: an interval
form in `Values`/`Domain`, `AtLeast`/`AtMost` prunings, and per-equation bounds
propagation from the same coefficients (all Gecode's linear propagators do).
Nonlinear equations keep `Deduction`s; a product with a settled factor can
later be handed to the system as a linear row, as CLP(Q,R) does. Rejected: a
tool only beside `deduce` (it can't combine with search or other constraints),
and a store of linear relations (relations between variables aren't
per-variable information; it would shape the store around one puzzle).

**Values.** Coefficients are scalars, and constants and values stay in `d`, so
coordinates are one variable each and one elimination serves both axes. `d`
needs zero, add, negate and scaling by a coefficient (plus exact division in
the integer variant).

**Law and termination.** The law is unchanged and per propagator. Every row
elimination produces is a combination of the system's equations with settled
values put in, so any assignment within the store that satisfies `holds`
satisfies every row; for a row `a·x = c` it has `x = c/a`, so `Keep x {c/a}`
keeps it. The proof needs one lemma, "derived rows are consequences": no rank,
uniqueness or equivalence. Propagation's measure is untouched, since the
propagator only emits `Keep`; elimination recurses on the rows not yet used as
pivots. A later theorem, "the reduced rows imply the originals", gives
"anything not settled really is free".

**Cost (estimated).** Dense elimination on X's part is about 3.6 × 10⁸ steps,
too slow. Sparse rows (`Map v coefficient`) pivoting on the fewest entries
eliminate the "at" and offset rows with no fill-in, leaving 321 midpoint rows
over about 435 unknowns: at most about 4.5 × 10⁷ steps, probably far fewer. The
propagator is stateless and re-eliminates on each wake (about twice in
`deduce`). Measure on the first build, with a 60 s stop point.

**Conflicts: the options.**
1. Global, first conflict (today): simple theorems, but an irrelevant mistake
   blocks every answer.
2. Collect: `deduce` returns what it settled plus every conflict. Cheap, but if
   the problem has no solution the values have no stated meaning.
3. Supports: each settled value and conflict carries the instructions it rests
   on, so a value means "these instructions force this", true even if the
   whole is inconsistent. More work. Fable's recommendation.
4. Wholeness separate: values are rationals, the system stays consistent, and
   non-whole points are checked for where they matter.

**Literature.** Gecode's linear propagators reason about one constraint at a
time ([reference](https://www.gecode.org/doc-latest/reference/group__TaskModelIntLI.html)).
Feydy and Stuckey (Constraints, 2009) use Gauss-Jordan elimination over systems
of linear constraints to build stronger propagators, the precedent for layer 3
([record](https://research.monash.edu/en/publications/propagating-systems-of-dense-linear-integer-constraints/)).
CLP(Q,R) works over rationals, with nonlinear constraints passive until enough
is known ([manual](https://www.swi-prolog.org/pldoc/man?section=clpqr)).
CP-SAT's presolve keeps affine relations between variables
([PresolveContext](https://developers.google.com/optimization/reference/sat/presolve_context/PresolveContext)).
Bareiss: fraction-free elimination ([Wikipedia](https://en.wikipedia.org/wiki/Bareiss_algorithm)).

**Decisions (Matt, 7 Dec 2026).**
- Rationals, not Fable's integers with gcd: `Rat` goes into std, and
  elimination is ordinary Gaussian elimination over a field. A half point is
  a value, not a mistake (replacing decision 3 above), and wholeness is
  checked where it matters (option 4). Day 7 probably gets its own
  coordinates type over `Rat`, since `Coords` is `Int`.
- Fable's design otherwise as written: the three layers, `Constraint.linear`
  carrying coefficients, day 7 stating both forms, and the names. Conflicts
  stay global for now; supports wait until a puzzle needs them.

**As built (7 Dec 2026).** `Aoc.Common.Linear` has `VectorSpace` (zero, add,
sub, scale by `Rat`; laws to come with the proofs), `LinearEquation`, and
`Linear.eliminate`/`Linear.solve`: Gauss-Jordan, adding one equation at a time
(fewest terms first) to rows each solved for its own pivot. `Constraint.linear`
is `Constraint.linearSystem` of one equation. Day 7 part 2 runs in about 2 s.
