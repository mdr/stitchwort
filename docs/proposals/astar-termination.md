# Proposal: how A* and the `InfiniteGraph` searches end without arbitrary fuel (SW-6864)

Design note only, 13 Dec 2026. Nothing here is built. It answers Matt's
question from the AoC session (13 Dec): how should std's A* terminate
without arbitrary fuel? It builds on [fuel.md](fuel.md) (D3952's rules),
[infinite-graphs.md](infinite-graphs.md) (D3965 to D3980) and
[well-founded-recursion.md](well-founded-recursion.md) (how `decreasing`
is compiled), and doesn't repeat them. Code is as of `4a3d437a5`. Four small
probes were checked with the main checkout's release binary (`check`, and
`test` for the two that pass); they are quoted in §2. Nothing was built.
Day 10's `fewestBroadcasts` and its `let expansions := 1000000` are not in
this checkout (they are in the AoC session's clone), so they are described
from the brief; `broadcastGraph` and the heuristic are read from the code.
The statements below are sketches in today's syntax, not checked: the
implementing lanes settle implicit arguments and instances.

## 0. Summary

**What users get.** A caller of A* on a finite state space writes the size
of that space instead of a guessed number, and std proves the search never
gives up within it. 2026 day 10 part 2 writes

```
let states := (region.tiles.size + robots.length) ^ robots.length
region.broadcastGraph.aStarBounded [robots] heuristic region.allSheltered
  (vertices := states) consistent bounded
```

(a sketch: the names of the region's cell count and the two proofs are
day 10's) and gets an `Option Nat` whose `None` is proved to mean "no sequence of
broadcasts shelters every robot". A caller without a proof still gives a
limit, but running out is its own answer, `GaveUp`, never the same `None`
as "no goal is reachable".

**The finding.** A number has to be passed, but nothing else does. Every
recursion in Stitchwort ends on a `Nat` computed from its arguments
(`decreasing` compiles to that; `docs/core.md:241-254`), and data can't be
taken out of a proof (`E-PROP-ELIM`, `docs/core.md:116`; probes 1 and 2).
So a finiteness witness can be fully erased (the set of 5.8e14 states is
never built, only mentioned in a proof), but its *size* must be a real
number at run time. A number is cheap: it is one big integer, counted down
once per expansion, as `expansions` is today.

**Recommendation.** Option 1, with a total wrapper on top (which is the
buildable form of option 2):

1. Keep the limit a count of expansions. Add the two theorems that give it
   a meaning: A* that stops with an empty queue has no reachable goal (any
   heuristic), and A* with a consistent heuristic that runs out has
   expanded more distinct reachable vertices than the limit.
2. Split the result: `Found cost | Unreachable | GaveUp`, so a limit that
   runs out fails and never answers (D2543; fuel.md rule 3).
3. Give callers a small kit for stating a bound: `graph.Bounded sources n`
   ("at most `n` vertices are reachable"), proved from an invariant that
   the edges keep plus a count of the values that satisfy it.
4. Add `aStarBounded` and `reachableBounded`: the same searches taking the
   bound's proof, with no give-up case in their result.
5. No kernel change. Recursion on an accessibility proof (the only way to
   drop the number too) was refused by D1980 and would be a large,
   trust-affecting change for the price of one argument.

**D questions:** D4081 to D4083 (§7). **Tickets:** four lanes, about two
hours of agent time, plus day 10's own proofs (§8).

## 1. Today, in the code

**A\*.** `InfiniteGraph.aStarFrom` (`crates/elab/src/std/InfiniteGraph/AStar.sw:79-96`)
pops the least queue entry. A popped goal is the answer. An entry whose
vertex `best` now has for a different cost is stale and dropped. Any other
entry expands its vertex and uses up one of `expansions`; with none left
the result is `None` (`:90`). The measure is `decreasing (expansions,
Graph.poppedSize popped)` (`:82`): an expansion lowers the first, a dropped
stale entry keeps it and shrinks the queue (`:96`).

Two things are missing, and both are what made `1000000` look suspicious:

- **`None` means two things.** The empty queue (`:85`) and no expansions
  left (`:90`) both return `None`, and the doc says so (`:107`: "`None` when
  it would need more or no goal is reachable"). That is fuel.md's "silent
  fallback" (`fuel.md:25`) in a mild form: an answer of "no route" that may
  be wrong.
- **No theorem speaks about `None`.** `AStarResult` (`:190-199`) and every
  theorem after it (`aStarSound`, `aStarAdmissible`, `aStarShortest`,
  `aStarToShortest`) start from `= Some cost`. Nothing says when the limit
  is enough, so no caller can justify a number, whatever number it is.

**The breadth-first searches.** These are in better shape, and are the
model for the answer:

- `breadthFirstWithin` and `reachableWithin` take `steps`
  (`InfiniteGraph.sw:300`, `:310`). That is not fuel: "within `steps`
  edges" is the question asked, and the theorems are exact
  (`breadthFirstWithinShortest`, `reachableWithinIff`, `:435`, `:476`).
  No change proposed.
- `reachableAtMost` takes `vertices` (`:539`). Its `None` means one thing,
  and says so: `reachableAtMostNone` (`:695`) returns a list of more than
  `vertices` distinct reachable vertices, and `reachableAtMostOfBound`
  (`:716`) says a caller who can list every reachable vertex in `vertices`
  places always gets `Some`. The list there lives only in the theorem: it
  is never built when the program runs. 2024 day 15 uses it this way
  (`infinite-graphs.md:404-418`).

So std already has the pattern for one search: a limit with a meaning, a
certificate when it is passed, and a theorem that a bound rules it out. A*
lacks all three.

**The finite searches** (`Graph.searchFrom`, `Graph/Search.sw:895`) need no
number because a `Graph` carries its vertex list: the measure is
`Graph.unsettledAt costs (graph.universe sources) settled`, the vertices of
that list not settled yet, and `Graph.unsettledAtFewer` (`:566`) proves
each settling lowers it. That measure counts over a real list. Day 10's
list would have up to 5.8e14 entries.

**Policy already decided.** fuel.md rule 2 (D3952, `fuel.md:275-281`): where
the bound comes from the input but `decreasing` can't see it, "the fuel is
computed from the input at the one call site, and its sufficiency is a
theorem". Rule 3 (`:282-291`): a finite state space is the first thing to
try before accepting a give-up, and "the result type says it gave up".
Rule 5 (`:297-299`): never an arbitrary constant with a silent fallback.
Day 10's `let expansions := 1000000` breaks rule 5 only because std gives
it nothing better to write. The `arbitrary-fuel` lint (`docs/syntax.md:867`)
doesn't see it: it looks for a hand-written fuel parameter in the
namespace's own code, and excludes `decreasing` definitions and calls into
another namespace.

## 2. What the language allows (option 2's question)

The brief asks whether a `decreasing` measure can come from erased data:
proof fields, a `∃ universe, …` in `Prop`, or well-founded recursion on a
relation. The answer has three parts.

**(a) A measure is a `Nat` computed from the arguments, and it is free at
run time.** `def f … decreasing m x` becomes `f.%go`, structural on a fuel
that starts at `Succ (m x)` (`docs/core.md:245-247`). Under `stitchwort
run` and JS the run body is used instead, "so the fuel, `f.%go` and the
measure are never computed there" (`docs/core.md:252`). Under the kernel's
evaluator (`stitchwort test`, `run --reference`, `byComputing`) the measure
is computed once per outside call and then counted down, one step a call.
So an expensive measure costs nothing in a compiled run, but tests would
still compute it once: `Graph.unsettledAt` over a 5.8e14-entry universe is
out, in tests as well as in principle.

**(b) A number can't be taken out of a proof.** Probe 1:

```
def hidden (some: ∃ (n: Nat) => n = n): Nat := match some with
  | Witness n same => n
```

`[E-PROP-ELIM] can't match on a proof of Exists to produce data … Matching
on one can only produce data when the proposition has at most one
constructor and every field is itself a proof.` So `∃ universe, …` can't
give the measure its number.

**(c) Recursion on an accessibility proof is refused.** Probe 2 declares
the textbook predicate (`Reach below n`, one constructor holding `∀ m,
below m n → Reach below m`) and recurses on it into `Nat`: the same
`E-PROP-ELIM`. That is rule 2 of case trees (`docs/core.md:116`): "no
field's type may mention `D` itself (D1980 …: with proofs compared
irrelevantly, recursion on such a proof could be unfolded without end)".
`well-founded-recursion.md:432-447` weighed this route (its option A) and
rejected it: a kernel change, slow in the checker, and Lean's own
experience is that such definitions don't compute well, so Lean made them
irreducible by default in 4.9 (that note's [L2]).

**(d) What does work: a number, plus a proof about it.** Two probes passed
`check` and `test` today.

Probe 3, a measure from a number, with the decrease proved from a
proof-only hypothesis, called with a 25-digit bound:

```
def climb (bound: Nat) (stop: Nat → Bool) (fits: ∀ (j: Nat) => stop j = False → j < bound) (i: Nat): Nat
    decreasing bound - i
:=
  match going: stop i with
    | True => i
    | False => climb bound stop fits (i + 1) [decreasing := arithmetic [fits i going]]

test "climb" := climb 1000000000000000000000000 (j => j >= 50) (j going => arithmetic [going]) 0 == 50
```

Probe 4, a total search over today's std, with the witness hidden in a
`Prop` and the give-up branch removed by contradiction (`Void.absurd` takes
a proof of `Void`, which has no constructors, so it may produce data,
`docs/core.md:119`):

```
def reachableFinite [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (vertices: Nat)
    (finite: ∃ (listed: List v) => (listed.length ≤ vertices)
      ∧ (∀ (vertex: v) => graph.Reachable sources vertex → vertex ∈ listed)):
    Set v :=
  match returned: graph.reachableAtMost sources vertices with
    | Some set => set
    | None =>
      Void.absurd
        (Exists.elim finite (listed (Both short covers) =>
          let (Witness set found) := InfiniteGraph.reachableAtMostOfBound graph sources vertices listed short covers
          Option.noneNotSome set (Eq.trans returned.flipped found)))
```

Its test ran with `vertices := 1000000000000` on a five-vertex graph. The
`finite` argument is a proposition, so it is erased when the program runs
(`docs/core.md:672`), and the list inside it is never built.

**So:** the witness can be erased today; only its size has to be passed.
Option 2 as the brief words it (no number at all) needs the kernel change
in (c). Option 2 with a number is option 1 wrapped in a function, and
needs nothing new.

**Other systems, briefly.** Idris 2 and Agda let a *data* argument be
marked erased (multiplicity `0`, `@0`): "the variable is erased at run
time" and may not be used "in a relevant position"
([Idris 2 docs, Multiplicities](https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html));
"values marked as erased are not present at run time"
([Agda docs, Run-time irrelevance](https://agda.readthedocs.io/en/latest/language/runtime-irrelevance.html)).
That would let a universe list be an erased argument, but a measure
computed from it would be erased data too, so it wouldn't serve a
fuel-compiled `decreasing` either (§4). Lean keeps accessibility (`Acc`)
in its proof universe and recurses on it into data
(`well-founded-recursion.md:262-273`, §4.2 there). Abel and Coquand show
that a theory with an impredicative, proof-irrelevant `Prop` loses
normalization, and note that Lean's theory has both equality and the
accessibility predicate in such a universe
([LMCS 16(2), 2020](https://lmcs.episciences.org/6606)). That is the
kind of hazard D1980 avoided. I did not check how Lean's Mathlib or Agda's standard
library package graph search over a finite type; no claim is made here.

## 3. Option 1: a justified bound as the limit

### 3.1 What works today

The call shape: day 10 can already write `expansions := states` with
`states` computed from the region. Counting down from 5.8e14, or from a
number with hundreds of digits, costs the same as from 1,000,000: the loop
tests and decrements one `Nat` per expansion, and never gets near zero.
What it can't do is prove anything about `None`.

### 3.2 What std needs

**(i) "The queue ran dry" means no goal is reachable.** No condition on
the heuristic. With the result split (§5):

```
theorem InfiniteGraph.aStarUnreachable ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat)
    (returned: graph.aStar sources heuristic goal expansions = Unreachable) (vertex: v)
    (reachable: graph.Reachable sources vertex):
    goal vertex = False
```

The existing invariant already holds what this needs: every vertex in
`best` is still queued, or expanded, not a goal, with each edge leading to
a vertex in `best` (`AStarState`, `AStar.sw:206-215`). With the queue
empty, every one is the second kind, and a walk from a source never leaves
`best`: the same walk induction as `aStarLeast` (`:467-498`). About 60
lines.

**(ii) Running out means the limit was passed, for a consistent
heuristic.**

```
theorem InfiniteGraph.aStarGaveUp ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat)
    (consistent: graph.Consistent heuristic goal)
    (returned: graph.aStar sources heuristic goal expansions = GaveUp):
    ∃ (expanded: List v) => (List.Distinct expanded)
      ∧ (expansions < expanded.length)
      ∧ (∀ (vertex ∈ expanded) => graph.Reachable sources vertex)
```

This is `reachableAtMostNone`'s statement (`InfiniteGraph.sw:695-698`)
with `Consistent` added. The condition is needed, not a convenience: with
a heuristic that is admissible but not consistent, A* expands a vertex
again each time it finds it for less, and Martelli's graphs force about
2^N expansions on N vertices (Martelli 1977, as reported in
[Felner et al., IJCAI 2009](https://ijcai.org/proceedings/2009/111)). So
no bound on the number of states limits the expansions of such a search,
in this code or any A* that re-expands.

The proof is the standard one, and the only hard part of this note's
work: with a consistent heuristic the popped keys never go down, so the
cost a vertex is expanded for is its least, `best` never improves it, and
it is never expanded twice. It needs a ghost list of expanded vertices
threaded through `aStarFromCorrect`'s induction (`:504-561`), in the proof
only. My estimate is 250 to 400 lines.

**(iii) A way to state and prove "at most `n` vertices are reachable".**

```
--| At most `vertices` different vertices are reachable from the `sources`.
def InfiniteGraph.Bounded (graph: InfiniteGraph v) (sources: List v) (vertices: Nat): Prop :=
  ∀ (reached: List v) => List.Distinct reached
    → (∀ (vertex ∈ reached) => graph.Reachable sources vertex)
    → reached.length ≤ vertices

--| A limit no smaller than a bound on the reachable vertices is never
--| passed.
theorem InfiniteGraph.aStarOfBound ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (vertices expansions: Nat)
    (consistent: graph.Consistent heuristic goal)
    (bounded: graph.Bounded sources vertices)
    (enough: vertices ≤ expansions):
    graph.aStar sources heuristic goal expansions ≠ GaveUp
```

`Bounded` is stated over lists of distinct vertices, not over a listed
universe, so that neither the caller nor std has to write down the set.
Callers reach it two ways:

```
--| Every reachable vertex is on `listed`.
theorem InfiniteGraph.boundedOfListed ∀ [auto eq: DecEq v] (graph: InfiniteGraph v) (sources listed: List v)
    (covers: ∀ (vertex: v) => graph.Reachable sources vertex → vertex ∈ listed):
    graph.Bounded sources listed.length

--| `holds` is true of each source and kept by each edge, and at most
--| `vertices` values satisfy it.
theorem InfiniteGraph.boundedOfInvariant ∀ (graph: InfiniteGraph v) (sources: List v) (holds: v → Prop)
    (vertices: Nat)
    (atSources: ∀ (source ∈ sources) => holds source)
    (along: ∀ (vertex: v) => holds vertex
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → holds next)
    (few: List.AtMost holds vertices):
    graph.Bounded sources vertices
```

The first is `List.distinctLength` (`List/Membership.sw:377`); the second
is `InfiniteGraph.walkKeeps` (`InfiniteGraph.sw:128`) and the definition.
`reachableAtMostOfBound` gets a `Bounded` form beside its listed one.

**(iv) A counting kit**, generic, in `List`: how many different values can
satisfy a property.

```
--| No list of different values that all satisfy `holds` is longer than
--| `count`.
def List.AtMost (holds: a → Prop) (count: Nat): Prop :=
  ∀ (items: List a) => List.Distinct items → (∀ (item ∈ items) => holds item) → items.length ≤ count

theorem List.atMostMem ∀ [auto eq: DecEq a] (xs: List a): List.AtMost (item => item ∈ xs) xs.length

theorem List.atMostWeaken ∀ (holds wider: a → Prop) (count more: Nat)
    (few: List.AtMost wider count) (implies: ∀ (item: a) => holds item → wider item) (le: count ≤ more):
    List.AtMost holds more

theorem List.atMostPairs ∀ [auto eqA: DecEq a] [auto eqB: DecEq b] (first: a → Prop) (second: b → Prop)
    (firsts seconds: Nat)
    (fewFirsts: List.AtMost first firsts) (fewSeconds: List.AtMost second seconds):
    List.AtMost (pair => (first pair.fst) ∧ second pair.snd) (firsts * seconds)

--| Lists of `length` items that each satisfy `holds`: at most `count ^ length`.
theorem List.atMostLists ∀ [auto eq: DecEq a] (holds: a → Prop) (count length: Nat)
    (few: List.AtMost holds count):
    List.AtMost (items => (items.length = length) ∧ (∀ (item ∈ items) => holds item)) (count ^ length)
```

I found no such lemmas in std (grep for tuples, words, products of
lists; only `List.distinctLength` and `List.pigeonhole`,
`List/Membership.sw:377`, `:409`). `atMostPairs` is the one with content
(split a distinct list of pairs by first component); `atMostLists` is
induction on `length` over it. They are generic counting facts that other
days will want (states that are a position and a direction, a pair of
positions, a tuple of counters).

### 3.3 What day 10 proves

The state is the list of robot positions; an edge is one broadcast, which
maps `region.move direction` over the list (`Day10.sw:38-45`).

1. **The invariant.** A state has `robots.length` positions, each either
   one of the starting positions or a cell of the grid. `List.map` keeps
   the length. `Region.move` returns the stepped position only when
   `region.isOpen` holds of it, which needs `region.tiles.at position` to
   be `Some`, so it is a cell; otherwise it returns the robot's position
   unchanged (`Day10.sw:38-39`). About 20 lines.
2. **The count.** `List.atMostMem` on `robots ++ cells`, then
   `List.atMostLists`: at most `(robots.length + cells) ^ robots.length`
   states. A few lines. The bound can be this loose (every cell, not only
   open ones) because the number costs nothing; a day that prefers
   `(open tiles) ^ robots` proves that robots start on open tiles instead.
3. **The heuristic is consistent.** `fewestStillNeeded` is the greatest of
   the robots' distances to a shelter (`Day10.sw:52-53`). One broadcast
   moves each robot at most one step, so each distance, and their maximum,
   drops by at most 1; at a goal every robot is on a shelter and the
   maximum is 0. Day 10 needs this anyway for `aStarShortest`. It rests on
   a fact about `breadthFirst` distances (neighbours' distances differ by
   at most 1), which may want a std lemma. This is the larger part,
   perhaps 60 to 100 lines.

Then `boundedOfInvariant` and `aStarOfBound` (or `aStarBounded`, §4) give
day 10 its theorem: the answer is the least number of broadcasts, and
`None` means no sequence shelters every robot. Difficulty: routine. None
of it is about search.

### 3.4 Run-time cost

None beyond today's. The loop is unchanged: one `Nat` test and decrement
per expansion. The proofs, `Bounded` and the ghost list are propositions
and are erased, in compiled runs and in the checker's evaluator alike
(`docs/core.md:232`, `:672`). The three-way result (§5) allocates what
`Option` did. Nothing here adds an ability or a closure to the loop, the
two things SW-6854 found the checker's evaluator charges for (row
eliminators about 59% of the gap, closure calls about 22%). Computing the
bound is one `Nat.pow` per region.

## 4. Option 2: a measure from a finiteness witness

**What works today.** §2: the witness can be a proposition; its size must
be an argument. So the buildable form is a wrapper over option 1:

```
--| A* on a graph with at most `vertices` reachable vertices, with a
--| consistent heuristic: the least cost of a walk from one of the
--| `sources` to a goal, and `None` when no goal is reachable
--| ([`InfiniteGraph.aStarBoundedSpec`]). The search never gives up: the
--| two proofs rule it out, and cost nothing when the program runs.
def InfiniteGraph.aStarBounded [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (vertices: Nat)
    (consistent: graph.Consistent heuristic goal)
    (bounded: graph.Bounded sources vertices):
    Option Nat

theorem InfiniteGraph.aStarBoundedSpec ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (vertices: Nat)
    (consistent: graph.Consistent heuristic goal)
    (bounded: graph.Bounded sources vertices) (cost: Nat):
    (graph.aStarBounded sources heuristic goal vertices consistent bounded = Some cost)
      ↔ graph.LeastCost sources goal cost

theorem InfiniteGraph.aStarBoundedNone ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (vertices: Nat)
    (consistent: graph.Consistent heuristic goal)
    (bounded: graph.Bounded sources vertices)
    (none: graph.aStarBounded sources heuristic goal vertices consistent bounded = None) (vertex: v)
    (reachable: graph.Reachable sources vertex):
    goal vertex = False

--| Every vertex reachable from the `sources`, on a graph with at most
--| `vertices` of them.
def InfiniteGraph.reachableBounded [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (vertices: Nat)
    (bounded: graph.Bounded sources vertices):
    Set v
```

Its body is `aStar … (expansions := vertices)` with the `GaveUp` arm
closed by `Void.absurd (aStarOfBound …)`, as probe 4 closes
`reachableAtMost`'s. The caller's code has no give-up case to handle and no
`Fail` to thread; the spec is an `↔` with no "within the limit" clause.
Day 10 proves exactly what §3.3 lists. Run-time cost: one extra `match` per
search.

**What the fuller form would need.** To drop `vertices` as well, the
recursion would have to run on the proof itself: accessibility in `Prop`,
eliminated into data. That means reversing D1980 for one shape of
proposition, deciding how proof-irrelevant comparison treats it (§2's
Abel and Coquand hazard), a compile scheme in `decreasing.rs` beside the
fuel one, and a `docs/core.md` change with a Fable soundness review. The
comparable past work is full proof irrelevance (stage 4 alone was SW-4673,
D3721 to D3724) and the fuel-compiled `decreasing` itself (stages 1 to 3d,
SW-199 and SW-253, many lanes). I would put it at days of Opus and Fable
lanes, against a benefit of one argument the caller can compute in a
line. Day 10 would still prove the same invariant, minus the count, which
is the short part (§3.3 step 2).

Erased data arguments (Idris 2's `0`, Agda's `@0`) are a second route
people ask about. They would let `universe: List v` be passed and erased,
but `decreasing` computes its measure under the checker's evaluator
(§2a), so tests would still try to count 5.8e14 states, unless
`decreasing` were also recompiled onto accessibility. It doesn't stand on
its own.

## 5. Option 3: other pieces

**Split `None` (recommended, D4082).** Limits fail, never choose (D2543).

```
--| How a search with a limit ended.
type InfiniteGraph.Search (a: Type) =
  | Found (value: a)
  | Unreachable
  | GaveUp
```

`aStar`, `aStarTo` and `aStarWith` return `InfiniteGraph.Search Nat`.
`search.orFail "…"` gives `{Fail} Option a`, failing on `GaveUp` with the
limit in the message, for callers who want a loud stop and no proof; the
loop itself stays pure and returns data. `reachableAtMost` keeps `Option
(Set v)`: its `None` already means one thing. `breadthFirstWithin` is
unchanged. The path-returning A* (SW-6861) should return the same type.

**A limit on discovered vertices instead of expansions (considered, not
recommended).** A* could give up when `best` holds more than `vertices`
entries, as `atMostFrom` does (`InfiniteGraph.sw:510-527`). The give-up
certificate would then need no `Consistent`: `best`'s keys are distinct and
reachable. But the number would no longer limit the work (an inconsistent
heuristic can still re-expand without bound in the number of vertices),
and the loop would need a measure with the sum of `best`'s costs in it,
which the abstract `Graph.Costs` table (`Graph/Search.sw:262-274`) can't
state without new laws. A limit that always bounds the work, and bounds
the states when the heuristic is consistent, is the better meaning for one
number. If a day ever needs the guarantee for an admissible-only
heuristic, this variant is the ticket to file.

**A measure from the heuristic plus a cost cap (not recommended).** "No
goal within cost `c`" is an honest question, like `reachableWithin`'s
steps. But it only ends the search if finitely many vertices lie within
cost `c`, which needs every edge to cost at least 1 and a bound on
branching that `edges: v → List (v, Nat)` doesn't give in advance. It
would still need a second limit. D3967 already deferred a cost-limited
Dijkstra until a day needs one (`infinite-graphs.md:326`).

**`{Partial}` (not recommended).** fuel.md rule 4 keeps it for processes
that may not stop and that we don't prove things about. Day 10 wants
theorems.

## 6. Recommendation

The end state, for all the `InfiniteGraph` searches:

| Search | Argument | Result | When the argument is enough |
|---|---|---|---|
| `breadthFirstWithin`, `reachableWithin` | `steps`: part of the question | as today | always (exact theorems, today) |
| `reachableAtMost` | `vertices`: a bound on reachable vertices | `Option (Set v)`, `None` = more than `vertices` (today) | `graph.Bounded sources vertices` |
| `reachableBounded` (new) | `vertices` and its proof | `Set v` | by construction |
| `aStar`, `aStarTo`, `aStarWith` | `expansions`: a limit on work | `Found cost \| Unreachable \| GaveUp` | `Consistent` and `Bounded sources n`, `n ≤ expansions` |
| `aStarBounded` (new) | `vertices` and two proofs | `Option Nat`, `None` = no goal reachable | by construction |

Why this and not the kernel route: every caller-visible gain is here
already. The 5.8e14-state set is never built, `None` means one thing, the
theorems carry no "within the limit" clause, and nothing runs slower. What
the kernel route would add is leaving out one computed number, and it
would reopen a soundness decision to do it.

What it costs: one hard proof in std (§3.2 ii), a result type that every
A* caller must now match three ways (or call `orFail`), and callers who
want the guarantee must prove their heuristic consistent, not merely
admissible. What it rules out: nothing later; an accessibility-based
`decreasing` could still replace the number inside `aStarBounded` without
changing its callers' proofs.

**Calls I made** (implementation and sequencing, reversible):

- The limit stays a count of expansions; the vertices-discovered variant
  is not built (§5).
- The "never gives up" theorems require `Consistent`. `aStarUnreachable`
  requires nothing.
- `Bounded` and `List.AtMost` are stated over distinct lists, not over a
  `Finite` instance or a listed universe: day 10's states are lists, not a
  type with a `Finite` instance (`std/core/Finite.sw:42`), and nobody
  should have to write the set down.
- Names (`Bounded`, `AtMost`, `Search`, `aStarBounded`, `reachableBounded`)
  are placeholders for the implementing lane to settle against std's
  naming; the guide (`docs/guide/06-namespaces-and-library.md:570-590`)
  and `docs/syntax.md` are updated in the lane that changes the result
  type.
- Day 10 uses the loose bound, every cell plus the starting positions
  (§3.3).

## 7. Decisions for Matt

- **D4081: Is "a computed bound plus std's proof that it is enough" the
  end state for search termination, with no kernel work to drop the number
  itself?** The alternative is recursion on an accessibility proof (reverse
  D1980 for that shape), days of kernel and review work to save callers
  one computed argument. [rec: yes, the bound; the kernel can't take a
  number out of a proof today, the number is free at run time, and the
  witness is already erased.]
- **D4082: Should A* return `Found cost | Unreachable | GaveUp` instead of
  `Option Nat`?** Today `None` is both "no route" and "limit reached". This
  changes the result type of `aStar`, `aStarTo` and `aStarWith`, and the
  guide's example. [rec: yes; D2543, and fuel.md rule 3 says the result
  type says it gave up.]
- **D4083: Should std offer searches that take the bound's proof as an
  argument (`aStarBounded`, `reachableBounded`), beside the limit ones?**
  They are the first std functions whose callers must supply a proof to
  call them at all, in exchange for a result with no give-up case.
  [rec: yes; they are a few lines each over the theorems, and they are
  what "terminates without fuel" looks like at the call site. The limit
  versions stay for callers without proofs.]

## 8. Tickets to file

In order; 1 and 2 can run together, 3 follows 1, 4 follows 2 and 3.
Estimates are agent time, from SW-6857 (all of A* with its proofs: Opus,
25 min against an estimate of 120).

1. **A*'s result type and the empty-queue theorem** (Sonnet, 30 min).
   `InfiniteGraph.Search`, `orFail`, the three functions and their
   theorems restated over `Found`; `aStarUnreachable`; the guide and
   `docs/syntax.md`. Needs D4082. Tests: the four `InfiniteGraph.aStar`
   tests by name; `check --std` of `InfiniteGraph/AStar.sw`; hash
   snapshots re-recorded. SW-6861 (the path) should land after it or
   adopt the type.
2. **The counting kit** (Sonnet, 40 min; Opus if `atMostPairs` stalls).
   `List.AtMost`, `atMostMem`, `atMostWeaken`, `atMostPairs`,
   `atMostLists`, with API docs. Tests: `check --std` of the file; one
   test per lemma's example.
3. **`Bounded` and "a consistent search never passes it"** (Opus, 45 min;
   the statement is fixed here, the invariant is the hard part).
   `InfiniteGraph.Bounded`, `boundedOfListed`, `boundedOfInvariant`,
   `aStarGaveUp`, `aStarOfBound`, and `reachableAtMostOfBound`'s `Bounded`
   form. The orchestrator checks the four statements against §3.2. Tests:
   `check --std` of the two `InfiniteGraph` files.
4. **The total searches** (Sonnet, 20 min). `aStarBounded`,
   `aStarBoundedSpec`, `aStarBoundedNone`, `reachableBounded` and its
   membership theorem; a guide paragraph. Needs D4083. Tests: two new
   tests by name; `check --std`.
5. **Day 10** (the AoC session's): the invariant, the count, consistency,
   then `aStarBounded`. A std lemma that neighbours' breadth-first
   distances differ by at most 1 may come back as a request.

Not covered: how the path-returning A* (SW-6861) carries a path in
`Found`; a `Finite`-instance route to `Bounded` for state types that have
one; whether the `arbitrary-fuel` lint should also flag a number literal
passed as a std search's limit from a program (a small lint ticket, if
wanted).
