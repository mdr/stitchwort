# Constraint solving libraries in functional languages

A short survey for a small constraint solver in `Aoc.Common`, first for AoC
2026 day 6 part 1 (lay the wiring out as a square grid). Written 6 Dec 2026
for Matt, from a day 6 session.

**How it was searched:** twelve web searches (6 Dec 2026) on the named works
and their areas: monadic constraint programming, lazy search, LogicT, Holmes,
propagators, FaCiLe, Oz computation spaces, cKanren and core.logic, certified
finite-domain solvers, CP proof logging, and effect handlers for search.
**Nothing was read in full:** every claim below comes from abstracts, library
documentation and search summaries, so details are unverified.

## The works

| Work | Language | Shape | Relevance |
|---|---|---|---|
| Monadic Constraint Programming (Schrijvers, Stuckey, Wadler, JFP 2009), Hackage `monadiccp` | Haskell | Model, solver and search kept apart; the solver is a monad, search strategies are composable search transformers | The same split as our sketch |
| Effect handlers for search heuristics (Schrijvers et al., PPDP 2014) | Haskell | The search tree as syntax; handlers express heuristics as tree transformations | Our `Each` handlers in that role |
| Modular lazy search for CSPs (Nordin and Tolmach, JFP 2001) | Haskell | Lazy search trees pruned by a pluggable labelling function; backjumping, forward checking and fail-first as instances | Elegant, but the lazy modular code was about 10× slower than direct recursion |
| LogicT (Kiselyov, Shan, Friedman, Sabry, 2005), Hackage `logict` | Haskell | Backtracking for any monad, with fair interleaving and bounded queries | General nondeterminism, as `Each` gives |
| Holmes (Harding, 2020) | Haskell | Propagator networks plus conflict-directed learning; a value is `Defined` (nothing or everything known) or `Intersect` (a shrinking candidate set) | Our domain, "anything" or a set, is a mix of the two |
| The Art of the Propagator (Radul and Sussman, MIT TR 2009) | Scheme | Cells gather partial information monotonically and merge additions | The theory behind "narrowing only removes" |
| FaCiLe (ENAC) | OCaml | A conventional library: integer and set domains, arithmetic, global constraints (all-different, cardinality), user constraints as functions | What a full library offers |
| Computation spaces (Schulte, Oz/Mozart, thesis 2000) | Oz | Propagation inside an encapsulated space; search by copying and recomputation; failure is a normal outcome | A clean semantics for try, narrow, back up |
| cKanren (Alvis et al., 2011); core.logic | Scheme; Clojure | Finite-domain constraints in miniKanren; core.logic's `fd/distinct` acts once its variables are ground (0.8.11 docs) | The weak all-different, as ours |
| A certified constraint solver over finite domains (Carlier, Dubois, Gotlieb, FM 2012); extended to n-ary constraints (Dubois, arXiv 2009.00583) | Coq, extracted to OCaml | AC3, AC2001 and labelling, with soundness and completeness proved in Coq; described as the first formally certified finite-domain solver; slower than unverified solvers | The closest prior art: our theorems, for our kind of solver |
| Proof logging with VeriPB (Gocht, McCreesh, Nordström, CP 2022, and follow-ups to CP 2026) | Solver-independent | The solver writes a proof that a checker verifies, including unsatisfiability and enumeration | The other route to trust: certify each run |

## Against our sketch

- **Same split.** A problem record, narrowing, and search as an ability with
  handlers: MCP's structure, with effect handlers in place of its search
  transformers.
- **Narrowing only removes.** The propagator view, and the basis of the Coq
  completeness proof: filtering keeps every value some solution uses, and
  labelling tries everything left.
- **Generic values, not integers.** FaCiLe, cKanren and core.logic are built
  around integer intervals; ours are sets of any ordered type, like Holmes and
  the Coq solver.
- **"Anything" as a domain.** Most libraries want every domain declared first
  (core.logic needs `fd/in`); our `None` is closer to Holmes's `Defined` or an
  empty propagator cell, and spares day 6 about 2.5 million initial values.
- **Links that list partners** (`d → Set d`) where textbook arc consistency
  tests pairs (`d → d → Bool`): cheap for sparse relations such as adjacency,
  less general.
- **A weak all-different**, settled values only, as core.logic's; real solvers
  reason about matchings.
- **`only` can stop at a second solution**, as bounded queries and search
  transformers allow.
- **Verified, not certified.** We want one theorem for every problem, as the
  Coq work did, not a certificate checked per run.

## Lessons

1. Prove it the way the Coq paper is split: narrowing keeps every solution,
   labelling is exhaustive, termination by total domain size.
2. Prefer plain recursion under `Each` to lazy modular search trees, for speed.
3. Start with two-variable links and the weak all-different, as the Coq work
   started with binary constraints.

## Sources

- [Monadic Constraint Programming (JFP 2009, PDF)](https://people.eng.unimelb.edu.au/pstuckey/papers/jfp09.pdf); [monadiccp](https://hackage.haskell.org/package/monadiccp-0.7.4)
- [Schrijvers et al., PPDP 2014 (PDF)](https://people.cs.kuleuven.be/~tom.schrijvers/Research/papers/ppdp2014.pdf)
- [Nordin and Tolmach, Modular lazy search for CSPs (PDF)](https://www.cs.tufts.edu/~nr/cs257/archive/andrew-tolmach/modular_lazy_search_jfp.pdf)
- [logict](https://hackage.haskell.org/package/logict/docs/Control-Monad-Logic.html); [LogicT paper record](https://experts.mcmaster.ca/display/publication2170026)
- [Holmes](https://Hackage.haskell.org/package/holmes)
- [The Art of the Propagator](https://dspace.mit.edu/handle/1721.1/44215); [Revised Report on the Propagator Model](https://groups.csail.mit.edu/mac/users/gjs/propagators/)
- [FaCiLe](https://ocaml.org/p/facile); [FaCiLe paper](https://hal-enac.archives-ouvertes.fr/hal-00938018)
- [Schulte, Programming Constraint Services (PDF)](https://www.ps.uni-saarland.de/Publications/documents/Schulte_PHD_2000.pdf)
- [cKanren (PDF)](https://www.schemeworkshop.org/2011/papers/Alvis2011.pdf); [core.logic fd/distinct](https://clojuredocs.org/clojure.core.logic.fd/distinct)
- [A certified constraint solver over finite domains](https://hal.archives-ouvertes.fr/hal-01126135); [n-ary extension](https://ar5iv.labs.arxiv.org/html/2009.00583)
- [An Auditable Constraint Programming Solver (CP 2022)](https://drops.dagstuhl.de/opus/volltexte/2022/16654/); [CP 2024 proof logging (PDF)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol307-cp2024/LIPIcs.CP.2024.11/LIPIcs.CP.2024.11.pdf)
