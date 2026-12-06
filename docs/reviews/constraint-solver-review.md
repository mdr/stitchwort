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
