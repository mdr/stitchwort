# Possibly infinite graphs in std

**Status:** survey and design, 5 Dec 2026 (SW-6085, Opus paper lane);
revised the same evening for Matt's answers to D3965 and D3966 (SW-6116):
the infinite layer is now a wrapper type, `InfiniteGraph v`, and today's
`Graph` keeps its name and shape. Nothing is built. Asked for by Matt
through the AoC session, with his addition: "it'd be good if we could
survey our Advent of Code solutions and make sure we've got something
that's fit for purpose in as many places as possible." Builds on the AoC
session's sketch, on [dense-distances.md](dense-distances.md) (the
`Graph.Costs` and `Graph.Index` work, which this leaves alone) and on
[fuel.md](fuel.md) (D3952's rules for fuel, `decreasing` and `{Partial}`).
Code is as of `8bbd75769` (SW-6084's rename: vertices, not states;
`Graph.fromNeighbours`), rechecked at `cc34704e7` for this revision.

Labels: **[checked]** read at the file given; **[cited]** read at the
source linked in §6 for this note; **[estimated]** my reckoning, not
measured; **[inferred]** my reasoning.

## 0. Summary

- **The problem.** std's `Graph` is finite by construction: an edge
  function, a list of vertices, and a proof that every edge leads to a
  listed vertex. That proof is what makes `reachable`, `breadthFirst` and
  `distances` total. A search with no vertex list can't use it: AoC 2026
  day 5 part 1 (everything within three button presses of 0, where values
  are unbounded) is a hand-written depth-first enumeration with its own
  64-line proof, and 2024 day 15's box pushing runs on fuel that fuel.md
  counted among its five worst sites.
- **The survey.** 29 graph-shaped searches across `aoc/` and the
  roguelike (§1). 7 use std's `Graph` today (3 of them through
  `Aoc.Common.GridGraph`); 22 are hand-written. Of those 22, 2 could use
  today's finite `Graph` already, 3 need the infinite layer proposed here,
  1 needs a small finite addition (connected components), and 16 are
  left as they are: 15 need something that isn't a reachability search
  at all (path counting and folds over acyclic graphs, 5 plus 2024 day
  10's part 2; runs of a step function until it repeats, 3; rounds to a
  fixpoint, 3; four one-offs: sorting, a keypad DP, a clique search,
  union-find), and in one (2024 day 17) the infinite layer would work but
  gain nothing.
- **The change.** A new record, `InfiniteGraph v`, holding each vertex's
  edges and no vertex list (Matt, D3965: "a wrapper type for
  `InfiniteGraph` still for conceptual clarity"). Built with
  `InfiniteGraph.fromNeighbours`, `fromEdges`, `fromMoves` (a puzzle's
  moves), or `graph.toInfinite` from a finite `Graph`. Its spec
  (`Walk`, `Reachable`, `ReachableWithin`) is stated on the type; its
  searches are methods that stay total: step-limited
  (`graph.breadthFirstWithin`, `graph.reachableWithin`), and one that gives
  up, saying so, past a number of vertices (`graph.reachableAtMost`,
  returning `Option`). Today's `Graph` keeps its record unchanged; the two
  share the breadth-first engine below the spec, and a small bridge
  (`Graph.walkToInfinite`) relates their walks when a proof needs it. No
  `{Partial}` search and no cost-limited Dijkstra until a day needs one.
- **What it should do.** Day 5 part 1 becomes
  `InfiniteGraph.fromMoves buttons Button.press |> .reachableWithin [0] (steps := 3) |> .sum`
  and its proof shrinks from 64 lines to about 15 **[estimated]**, through
  a generic std lemma that turns walks in a graph of moves into move
  sequences. 2024 day 15 loses a fuel site (one of fuel.md's five worst).
  With the optional components stage and two migrations onto today's
  `Graph`, 13 of the 29 searches would run on std's graph code, against 7
  now.
- **Decisions** (§7): D3965 answered no (the wrapper), D3966 answered yes;
  D3967, D3969 and D3970 stand unchanged; **D3980 replaces D3968** (names,
  restated for the type). **Work:** five stages, about 4 agent-hours in
  all with the optional ones **[estimated]** (§9); stage 1 starts when
  D3980 and D3967 are answered.

## 1. Survey

How to read the table. *Today*: **std** is std's `Graph` directly,
**grid** is std's `Graph` through `Aoc.Common.GridGraph` (`stepGraph`,
`boxGraph`, `Grid.graph`), **hand** is hand-written. *Needs* lists what
the search depends on. *Proofs* is the day's proof files (lines, by
`wc -l` over `Proofs/`) and how the search's part reads. *Served by*
names what in this design (or today's std) would cover it; **out** marks
what the design deliberately leaves out (§5.3). All rows **[checked]** at
the file and function named, under `aoc/src/Aoc/` unless stated.

| # | Where | Computes | Today | Needs | Proofs | Served by |
|---|---|---|---|---|---|---|
| 1 | 2020 d7 `Rules.outside` (Day07.sw) | colours that can hold a shiny gold bag | std: `fromNeighbours` + `reachable` | finite vertex list (colours) | 861 lines; Part1 uses `Graph.reachableIff` | today's `Graph` |
| 2 | 2020 d7 `RuleBook.bagsToDepth` | bags inside a bag (weighted sum over a DAG) | hand, fuel = rules + 1, `Fail` on a cycle | DAG fold with multiplicities, cycle detection | Depth.sw proves running out means a cycle | out: DAG fold |
| 3 | 2020 d8 `Code.runFrom` | accumulator when the program first repeats an instruction | hand, `decreasing unvisited.size` | out-degree 1, first repeat | 392 lines | out: run until repeat |
| 4 | 2020 d10 `onwardFrom` / `waysFrom` | adapter arrangements (paths through a sorted DAG) | hand DP | path counting | 309 lines | out: path counting |
| 5 | 2020 d20 `Jigsaw.rowAfter` / `rowsFrom` | tiles in a row, rows down | hand, fuel = tiles | out-degree ≤ 1 chain | 1,090 lines (no completeness theorem, fuel.md §2) | out: run until repeat |
| 6 | 2021 d9 `HeightMap.basinSize` | basin sizes (flood fill) | grid: `Grid.graph` + `breadthFirst` | finite grid | 333 lines; Part2 uses `breadthFirstCorrect` | today's `Graph` |
| 7 | 2021 d11 `Cavern.cascade` | octopuses that flash in a step | hand, rounds = cells | threshold fixpoint, not reachability | 637 lines | out: fixpoint rounds |
| 8 | 2021 d12 `routesFrom` | every path start→end under visit rules | hand, step bound proved | all paths, per-path state | 1,060 lines | out: path enumeration |
| 9 | 2021 d15 `RiskMap.graph` | lowest total risk | grid: `boxGraph` + `distances` with `boxIndex` | weights, all distances, dense index | 345 lines; Search.sw uses `distancesShortest` | today's `Graph` |
| 10 | 2024 d5 `Update.reorder` | pages in rule order | hand: `sortWith` on the rule relation | an order, not a search | 334 lines | out: sorting suffices |
| 11 | 2024 d6 `Lab.patrolFrom`, `Sightlines.loopsFrom` | guard's visited cells; whether she loops | hand, budget = states | out-degree 1, first repeat | 1,241 lines | out: run until repeat |
| 12 | 2024 d10 `TopographicMap.trailEnds` | part 1: distinct 9s nine steps up; part 2: number of trails | hand DFS, exactly 9 steps | part 1 reachability on a finite grid; part 2 path counting | 364 lines (`memTrailEnds`) | part 1: today's `Graph` (migration); part 2 out: path counting |
| 13 | 2024 d12 `Garden.fill` | a region (flood fill) | hand DFS, `decreasing` | finite grid, reachability | 1,656 lines in all (Fill.sw `fillCorrect`, Joined.sw) | today's `Graph` (migration) |
| 14 | 2024 d12 `Garden.regionsFrom` | all regions (connected components) | hand, over `fill` | components of a symmetric graph | Regions.sw | proposed `Graph.components` (stage 4) |
| 15 | 2024 d15 `Warehouse.gather` | boxes a push moves, or a wall | hand, fuel = 2 × boxes + 1 (silent wall on running out, fuel.md §2) | closure with no vertex list to hand | Part2.sw | proposed `InfiniteGraph.reachableAtMost` |
| 16 | 2024 d16 `Maze.fromStart` / `toEnd` | lowest score; tiles on best paths | std: `Graph` record + `distances`, both ways | weights, all distances, state space (position × facing) | 780 lines; `distancesShortest`, `boundAlong` | today's `Graph` |
| 17 | 2024 d17 `candidates` | initial A values that print the program | hand, layered over unbounded values (a → 8a + 0..7), filter per layer | unbounded vertices, depth = output length | 441 lines (Search.sw) | `reachableWithin` could, over (value, layer) vertices, but gains nothing: no repeats to merge **[inferred]**; left as is |
| 18 | 2024 d18 `MemorySpace.fromStart` | fewest steps to the exit; first blocking byte | grid: `stepGraph` + `breadthFirst` | finite grid, a target | 334 lines; `breadthFirstShortest` | today's `Graph` |
| 19 | 2024 d19 `waysForSuffixes` | ways to make a design (paths through a suffix DAG) | hand DP | path counting | 256 lines | out: path counting |
| 20 | 2024 d20 `Racetrack.fromStart` / `toEnd` | times along the track, for cheats | std: `Graph` record + `breadthFirst` both ways | finite vertex list, all distances | 647 lines; `breadthFirstShortest` | today's `Graph` |
| 21 | 2024 d21 `Keypad.routes` + `Costs` | fewest presses through robot layers | hand DP over keypad pairs | DP over layers, two L-routes | 576 lines | out: not a search |
| 22 | 2024 d23 `Links.largestFrom` | largest clique | hand branch and bound | cliques | 830 lines | out: not reachability |
| 23 | 2024 d24 `settle` | wire values (gates fire when ready) | hand rounds, `decreasing waiting.length` | topological evaluation | 1,090 lines | out: fixpoint rounds |
| 24 | 2025 d4 `settleRows` | rolls left after repeated removal | hand, `decreasing countRolls` | grid peeling to a fixpoint | 704 lines | out: fixpoint rounds |
| 25 | 2025 d7 `splitsBelow` and part 2 | beam splits; timelines | hand, row by row over `Vec Bool` | layered DAG, counts | 559 lines | out: path counting |
| 26 | 2025 d8 `Circuits.connect` | circuit sizes after joins; last join | hand union-find by labels | incremental components | 1,015 lines | out: union-find |
| 27 | 2026 d5 `reachable` (part 1) | values within three presses of 0 | hand DFS enumeration, then `.unique` | unbounded vertices, a step limit | 64 lines (`memReachable`) | proposed `InfiniteGraph.reachableWithin` |
| 28 | 2026 d5 `buttonGraph` (part 2) | values reachable on a four-digit screen | std: `fromNeighbours (0 ..< 10000)` + `reachable` | finite vertex list | none | today's `Graph` |
| 29 | games/rogue `goalReachable` (Proofs/Reach.sw) | the stairs can be walked to on every level | no search: proved by construction, its own `Walk` over directions | a walk spec over open cells, no vertex list | Reach.sw | `InfiniteGraph.Walk` could state it; not worth migrating (§8) |

Not in the table, because nothing in them is graph-shaped: cellular
automata (2020 d11, 2020 d17, `Aoc.Common.Life`), 2018 d6 (nearest
coordinate by distance), 2020 d19 (grammar matching with fuel), 2024 d15
part 1's `firstFree` (a ray), 2021 d17 (simulation), and the roguelike's
monster steps (`Position.closerTo`, greedy, one step).

**Headline numbers.** 29 searches. 7 use std's `Graph` (rows 1, 6, 9, 16,
18, 20, 28; rows 6, 9 and 18 through `GridGraph`); 22 are hand-written.

| Served by | Rows | Count |
|---|---|---|
| std's `Graph` today, in use | 1, 6, 9, 16, 18, 20, 28 | 7 |
| std's `Graph` today, hand-written (migrations) | 12 part 1, 13 | 2 |
| `InfiniteGraph` (this note) | 15, 27, and 29's statement | 3 |
| `Graph.components` (optional stage 4) | 14 | 1 |
| **total on std's graph code after this note** | | **13** |
| path counting and folds over a DAG | 2, 4, 8, 19, 25 (and row 12's part 2) | 5 |
| run a step function until it repeats or stops | 3, 5, 11 | 3 |
| rounds to a fixpoint | 7, 23, 24 | 3 |
| one-offs (sorting, keypad DP, cliques, union-find) | 10, 21, 22, 26 | 4 |
| the infinite layer would work, but gains nothing | 17 | 1 |
| **left as they are** | | **16** |

Row 12 is counted once, as served, by its part 1; its part 2 (counting
trails) belongs with the path counting.

What the survey says about the design:

- **Unbounded vertices are rare.** Two searches have no vertex list at all
  (rows 17, 27), and one has a vertex list it would be wasteful to build
  each time (row 15: a fresh set of every box cell per move, 20,000 moves
  **[inferred]**). So the infinite layer is small, and the finite `Graph`
  stays the workhorse.
- **The biggest gap isn't infinity, it's counting.** Five hand-written
  searches, and 2024 day 10's part 2, count or fold over paths in an acyclic graph (adapter
  arrangements, trail ratings, towel designs, beam timelines, bags inside
  bags, cave routes). None is a reachability question, so neither layer
  serves them. That is a separate note (D3970).
- **Two hand-written flood fills duplicate std** (rows 12 part 1, 13).
  2024 day 12's fill and its proofs are 1,656 lines in all; on
  `Graph.reachable` the fill's correctness is `Graph.reachableIff` plus a
  translation of walks into chains of touching plots **[estimated]** a
  few hundred lines less. These are migrations, filed by the orchestrator
  (§8).

## 2. The problem

`Graph v` (crates/elab/src/std/Graph/Search.sw) **[checked]**:

```
type Graph (v: Type) = {
  edges: v → List (v, Nat),
  vertices: List v,
  listed: ∀ (vertex next: v) (weight: Nat) => (next, weight) ∈ edges vertex → next ∈ vertices
}
```

`breadthFirst` ends because each level settles a listed vertex
(`decreasing Graph.unsettledIn graph.vertices settled`), and Dijkstra's
`searchFrom` because each round settles one or shrinks the queue. Without
`vertices` neither measure exists, and with infinitely many reachable
vertices neither search can end. `fromEdges` and `fromNeighbours` dodge
the proof by dropping edges that leave a given list, which is right when
the puzzle has a natural bound (2026 d5 part 2's four-digit screen) and
wrong when it doesn't (part 1: no bound on values, only on presses).

So day 5 part 1 is hand-written:

```
def reachable (buttons: List Button) (value: Nat): (presses: Nat) → List Nat
  | 0 => [value]
  | Succ fewer => [value, ..buttons.flatMap (button => reachable buttons (button.press value) fewer)]
```

It never merges repeats, so it visits 9^k paths at depth k rather than
the distinct values (at three presses with 9 buttons, 820 either way, but
it grows as 9^k while distinct values may grow slower, since Backspace
and DivideBy collapse values **[inferred]**), and it has its own proof
`memReachable` relating its list to button sequences.

## 3. The design

### 3.1 A wrapper type, `InfiniteGraph v`

Matt's answer to D3965 (5 Dec 2026): "I'm interested in having a wrapper
type for `InfiniteGraph` still for conceptual clarity (and the current
finite `Graph` can keep its independent shape still)." So the infinite
layer gets a name of its own, and today's `Graph` record is left exactly
as it is (D3966: it keeps the name `Graph`).

```
--| A graph that may have infinitely many vertices: each vertex's edges,
--| with their costs, and no list of vertices. Each vertex still has finitely
--| many edges, since they come as a list. Searches on it end by a limit the
--| caller gives (`reachableWithin`'s steps, `reachableAtMost`'s vertices),
--| never by running out of vertices.
type InfiniteGraph (v: Type) = {
  edges: v → List (v, Nat)
}
```

What it holds, and why weighted edges rather than bare neighbours (my
call, §4): the same `edges` field as `Graph` (Search.sw:25-29
**[checked]**), so a walk in either is the same kind of thing (a list of
`(vertex, cost)` steps), a finite graph turns into an infinite one by
copying one field, and a later cost-limited search fits without changing
the type. Every operation proposed here counts edges and ignores costs, as
`Graph.breadthFirst` does (Search.sw:1640-1644 **[checked]**).

It carries no invariant. That is what §5.1 of the first version held
against it; Matt's reason is the name in signatures and at call sites
("conceptual clarity"), which the record gives and a bare function
doesn't. **[inferred]** The record costs one constructor per call site,
which the builders below hide.

### 3.2 Building one

| Builder | Gives | Notes |
|---|---|---|
| `InfiniteGraph.fromNeighbours neighbours` | each neighbour one edge away at cost 1 | the twin of `Graph.fromNeighbours` (Search.sw:64) without the vertex list |
| `InfiniteGraph.fromEdges edges` | the edges as given | the twin of `Graph.fromEdges` (Search.sw:38), nothing filtered |
| `InfiniteGraph.fromMoves moves apply` | from each vertex, one edge per move, to `apply move vertex`, at cost 1 | `fromNeighbours (vertex => moves.map (move => apply move vertex))`: a puzzle's state space given by its buttons, moves or instructions |
| `graph.toInfinite` (on a finite `Graph`) | the same edges, forgetting the vertex list | for using the step-limited searches on a finite graph; one field copied |

`fromMoves` is new in this revision. Day 5 is "press any of these buttons"
and its spec is stated over sequences of presses (Spec.sw
`ReachableWithin`, aoc/src/Aoc/Year2026/Day05/Spec/Spec.sw **[checked]**);
the builder names that shape, and the lemma that turns walks into move
sequences (§3.4) is stated on it, so a day using it needs no
`fromNeighbours` lambda and no unfolding.

The reverse direction, restricting an infinite graph to a vertex list, is
today's `Graph.fromEdges graph.edges vertices`; no new builder (§4).

### 3.3 The spec, on `InfiniteGraph`

```
--| Edges followed from `start`, each one of the edges out of the vertex
--| before it, ending at `finish`.
def InfiniteGraph.Walk (graph: InfiniteGraph v) (start: v): (path: List (v, Nat)) → (finish: v) → Prop
  | [], finish => start = finish
  | [(next, weight), ..rest], finish => ((next, weight) ∈ graph.edges start) ∧ (graph.Walk next rest finish)

--| Some walk from one of the `sources` ends at `vertex`.
def InfiniteGraph.Reachable (graph: InfiniteGraph v) (sources: List v) (vertex: v): Prop :=
  ∃ (source: v) (path: List (v, Nat)) => (source ∈ sources) ∧ graph.Walk source path vertex

--| Some walk of at most `steps` edges from one of the `sources` ends at `vertex`.
def InfiniteGraph.ReachableWithin (graph: InfiniteGraph v) (sources: List v) (steps: Nat) (vertex: v): Prop :=
  ∃ (source: v) (path: List (v, Nat)) => (source ∈ sources) ∧ (path.length ≤ steps) ∧ graph.Walk source path vertex
```

`Walk` has the same clauses as `Graph.Walk` (Search.sw:96-98
**[checked]**); `Reachable` the same body as `Graph.Reachable`
(Search.sw:1940-1941). They are separate definitions, because the types
are separate, and §3.6 relates them.

Lemmas, all on `InfiniteGraph` (the first version's §3.2 list, moved onto
the type; names my call):

- `InfiniteGraph.walkAppend`, `InfiniteGraph.walkSnoc`: as `Graph`'s
  (Search.sw:111-125).
- `InfiniteGraph.reachableWithinMono`: more steps reach more.
- `InfiniteGraph.reachableIffWithin`: reachable is reachable within some
  number of steps.
- `InfiniteGraph.reachableIffReaches`: `graph.Reachable [source] vertex`
  is `Relation.Reaches` of the edge relation (std's reflexive-transitive
  closure, crates/elab/src/std/Relation/Relation.sw).
- `InfiniteGraph.walkFromNeighbours`: a walk in `fromNeighbours
  neighbours` is a list of vertices each a neighbour of the one before,
  every cost 1.
- `InfiniteGraph.reachableWithinMoves` (§3.4).

### 3.4 Operations, as methods

| Operation | Returns | Total how | Spec theorem |
|---|---|---|---|
| `graph.breadthFirstWithin sources (steps := n)` | `Map v Nat`: the fewest edges to each vertex within `n` | structural on `steps` | `breadthFirstWithinShortest`: each value is the length of a shortest walk, and every vertex within `n` is found |
| `graph.reachableWithin sources (steps := n)` | `Set v` | the keys of `breadthFirstWithin` | `reachableWithinIff`: `vertex ∈ graph.reachableWithin sources (steps := n) ↔ graph.ReachableWithin sources n vertex` |
| `graph.reachableAtMost sources (vertices := n)` | `Option (Set v)` | measure: `n` minus vertices settled | `reachableAtMostSome`: `Some set` means `vertex ∈ set ↔ graph.Reachable sources vertex`; `reachableAtMostNone`: `None` means more than `n` distinct vertices are reachable; `reachableAtMostOfBound`: if every reachable vertex is on some list of length `n`, the result is `Some` |
| `graph.neighbours vertex` | `List v` | | `(graph.edges vertex).map .fst` |

And the bridge lemma for moves:

```
--| In a graph of moves, a vertex is reachable within `steps` from `start`
--| exactly when some sequence of at most `steps` of the moves takes `start`
--| there.
theorem InfiniteGraph.reachableWithinMoves ∀ (moves: List m) (apply: m → v → v)
    (start: v) (steps: Nat) (vertex: v):
    (InfiniteGraph.fromMoves moves apply).ReachableWithin [start] steps vertex
      ↔ ∃ (sequence: List m) => (sequence.length ≤ steps)
        ∧ (∀ (move ∈ sequence) => move ∈ moves)
        ∧ (sequence.foldLeft start (vertex move => apply move vertex) = vertex)
```

This is day 5's `memReachable` (aoc/src/Aoc/Year2026/Day05/Proofs/Part1.sw:6-46
**[checked]**) in general form; the right-hand side is day 5's spec with
`showsAfter` (Spec.sw) unfolded.

Notes, carried over from the first version where unchanged:

- **The step-limited search reuses the proved engine.** Breadth-first's
  level step, `Graph.visitEdges` (Search.sw:1451), already takes a plain
  edge list and a settled map; `visitFrontier` and `breadthFrom`
  (Search.sw:1627) take the `Graph`, but only `breadthFrom`'s `decreasing
  Graph.unsettledIn graph.vertices settled` uses the vertex list
  **[checked]**. So stage 1 makes `visitFrontier` and its lemmas take an
  edge function (the `Graph` versions passing `graph.edges`), and
  `breadthFirstWithin` recurses on `steps` instead. That changes `Graph`'s
  internals, not its record or its public statements. **[inferred]**
  that most of the correctness proof (Search.sw:1451-1910) carries over.
- **`reachableAtMost` is fuel with an explicit give-up** (fuel.md rule 3,
  D3952), but its `None` says exactly what running out means, and
  `reachableAtMostOfBound` lets a caller with a bound prove `Some`.
- **No cost-limited Dijkstra, no `{Partial}` search** (D3967, unchanged by
  the wrapper; §5.3).
- **Costs.** No `.time` statement (std states none for any `Graph`
  operation, **[checked]**: no `time` in Search.sw beyond comments).
  **[estimated]** `breadthFirstWithin` does a map lookup and at most one
  insert per edge out of each vertex within `n - 1` steps.

### 3.5 What the call sites become

**AoC 2026 day 5, part 1.** Today (aoc/src/Aoc/Year2026/Day05/Day05.sw
**[checked]**) it is a hand-written enumeration and `.unique`:

```
def reachable (buttons: List Button) (value: Nat): (presses: Nat) → List Nat
  | 0 => [value]
  | Succ fewer => [value, ..buttons.flatMap (button => reachable buttons (button.press value) fewer)]

def solvePart1 (buttons: List Button): Nat := reachable buttons (value := 0) (presses := 3) |> .unique |> .sum
```

On `InfiniteGraph`:

```
def solvePart1 (buttons: List Button): Nat :=
  InfiniteGraph.fromMoves buttons Button.press |> .reachableWithin [0] (steps := 3) |> .sum
```

`reachable` goes. The proof (Proofs/Part1.sw, 64 lines today, of which
`memReachable` is 41) becomes about 15 **[estimated]**:

```
theorem part1Correct ∀ (buttons: List Button):
    ∃ (values: List Nat) => List.Distinct values
      ∧ (∀ (value: Nat) => value ∈ values ↔ ReachableWithin buttons 3 value)
      ∧ solvePart1 buttons = values.sum :=
  let graph := InfiniteGraph.fromMoves buttons Button.press
  let reached := graph.reachableWithin [0] (steps := 3)
  (
    reached.toList,
    Set.toListDistinct reached,
    value =>
      Iff.trans (Set.memToList reached value)
        (Iff.trans (InfiniteGraph.reachableWithinIff graph [0] 3 value)
          (InfiniteGraph.reachableWithinMoves buttons Button.press 0 3 value)),
    Set.sumByToList reached (key => key)
  )
```

The statement `part1Correct` is unchanged. `Set.toListDistinct`
(Set/Spec.sw:695), `Set.memToList` (Set/Spec.sw:495), `Set.sumByToList`
(Set/Spec.sw:491) and `Iff.trans` (core/Logic.sw:31) exist **[checked]**;
`Set.sum` is `set.sumBy (key => key)` (Set/Set.sw:264), so the last
component may need one more step from `List.sumBy` to `List.sum`
**[inferred]**. Whether the right-hand side of `reachableWithinMoves`
meets `ReachableWithin buttons 3 value` by computing (through `showsAfter`)
or needs an `unfold` is for the stage to find.

Part 2 (`buttonGraph` on `Graph.fromNeighbours … (0 ..< displayLimit)`)
is untouched: it is a finite graph, and what holds it up is the lazy
natives work (SW-6110 to SW-6113), not this.

**AoC 2024 day 15, part 2.** Today `Warehouse.gather`
(aoc/src/Aoc/Year2024/Day15/Day15.sw:121-132 **[checked]**) walks pending
cells with fuel `2 * warehouse.boxes.size + 1`, and running out returns
`None`, the same as a wall (fuel.md §2). On `InfiniteGraph`, the cells a
push must empty are a reachability question: from the robot's next cell,
a cell covered by a box leads to the cells that box moves into, and a wall
leads nowhere.

```
--| The cells a push in `direction` must empty, as a graph: a cell covered
--| by a box leads to the cells that box moves into.
def Warehouse.pushGraph (warehouse: Warehouse) (direction: Direction): InfiniteGraph Cell :=
  InfiniteGraph.fromNeighbours (cell =>
    if cell ∈ warehouse.walls then [] else warehouse.boxesAt cell |> .flatMap (box => frontOf box direction))

def Warehouse.moveWide (warehouse: Warehouse) (direction: Direction): Warehouse :=
  let next := warehouse.robot.step direction
  match (warehouse.pushGraph direction).reachableAtMost [next] (vertices := 2 * warehouse.boxes.size + 1) with
    | Some cells =>
      if cells.toList.any (cell => cell ∈ warehouse.walls) then warehouse
      else
        let group := cells.toList.flatMap warehouse.boxesAt |> .toSet
        { warehouse | boxes = warehouse.boxes.difference group |> .union (group.map (.step direction)), robot = next }
    | None => warehouse
```

(Illustrative; the stage writes it however the day reads best.) The `None`
arm is the cap, never taken once the bound is proved. The day's proofs (Proofs/Part2.sw: `gatherOk` at
line 80 and its invariant at line 43) restate over `pushGraph`'s
reachable cells, and the bound the comment at Day15.sw:136 argues ("each
box adds at most two cells") becomes `reachableAtMostOfBound`'s
hypothesis, so `None` from the cap is proved not to happen and fuel.md's
"running out looks like a wall" goes. Part 2's correctness theorems keep
their statements.

### 3.6 How `Graph` and `InfiniteGraph` relate

Matt asked for `Graph` to keep its own shape, so neither type contains
the other. They meet through one function and three facts:

- `graph.toInfinite = { edges = graph.edges }`.
- `Graph.walkToInfinite`: `graph.toInfinite.Walk start path finish ↔
  graph.Walk start path finish`. The clauses are the same and
  `toInfinite`'s edges are `graph.edges` by computing, so this is an
  induction of about 8 lines **[estimated]**. With it,
  `Graph.reachableToInfinite` follows.
- `Graph.walkFromEdges`: a walk in `Graph.fromEdges edges vertices` is a
  walk in `InfiniteGraph.fromEdges edges` whose every vertex after the
  start is listed (both ways), so a fact proved about an unbounded graph
  transfers to its restriction (`Graph.fromEdgesEdge`, Search.sw:48, is
  the one-edge case).

**Is the bridge needed now?** No. Neither call site in §3.5 mentions a
finite graph, and the step-limited engine is shared below the spec (§3.4),
not through it. The bridge is wanted when a proof crosses the two: say,
showing day 5 part 2's answer includes part 1's values whenever those are
under 10,000, or a day that searches a bounded region of an unbounded
puzzle. So it is the last stage (§9), filed but not urgent; my call.

The first version's alternative, one `Walk` with `Graph.Walk` an
abbreviation for it (so every existing proof is automatically a proof
about the shared notion), would tie `Graph`'s definitions to
`InfiniteGraph`'s; that runs against "independent shape", and it changes
`Graph.Walk`'s hash and every day above it for no current user. Two short
definitions and an 8-line lemma instead. **[inferred]**

## 4. Calls I made

Mine to make (implementation, sequencing, reversible), recorded here:

- `InfiniteGraph` holds weighted `edges`, the same field as `Graph`, not
  bare `neighbours` (§3.1): walks have one shape, `toInfinite` is a field
  copy, and a cost-limited search would fit later. Users build it with
  `fromNeighbours` or `fromMoves` and never see a cost.
- `InfiniteGraph.Walk` and `Graph.Walk` are separate definitions related
  by `Graph.walkToInfinite` (§3.6), not one definition, following "keeps
  its independent shape"; the shared code is the breadth-first engine
  below the spec.
- The step-limited methods live on `InfiniteGraph` only. A finite graph
  uses them through `graph.toInfinite.reachableWithin …`; no duplicates on
  `Graph` until a day wants one.
- No `InfiniteGraph.restrict vertices`: `Graph.fromEdges graph.edges
  vertices` already says it.
- `InfiniteGraph.fromMoves` and `reachableWithinMoves` go in std, not in
  day 5: puzzle state spaces are graphs of moves.
- `reachableWithin` is the keys of `breadthFirstWithin`, as `reachable` is
  the keys of `breadthFirst`: one engine, one proof.
- File placement: wherever std's layout puts a top-level type (a new
  `crates/elab/src/std/InfiniteGraph/` folder, as each top-level std name
  has its own, from the folder listing **[inferred]**), with the
  generalised engine left in Graph/Search.sw.
- No `.time` statements in this work.
- 2024 d17's `candidates` and the roguelike's `Walk` stay as they are
  (§8); rows 12 part 1 and 13 are migrations onto today's `Graph`, filed
  by the orchestrator, needing no decision.

## 5. Alternatives

### 5.1 No type: the edge function is the infinite graph

The first version's recommendation (old D3965): searches take a
`neighbours` function directly (`Graph.reachableWithin (value =>
buttons.map (.press value)) [0] (steps := 3)`), and the spec is stated on
the function (`Graph.WalkBy`). Fewer names and no constructor, but the
infinite layer has no name in signatures. Matt chose the wrapper (D3965,
5 Dec 2026). It served the same survey rows as the type does.

### 5.2 `Graph` for the possibly infinite one, `FiniteGraph` for today's

Declined (D3966, rec accepted): the common case keeps the short name.

### 5.3 What the design leaves out, and why

Unchanged by the wrapper:

- **A `{Partial}` search** (an unlimited `reachable` on `InfiniteGraph`).
  Stage 1 `{Partial}` code is opaque to proofs (fuel.md §3), so day 5's
  theorem would be lost; no surveyed search needs it.
- **Fuel-taking searches with a silent result**: ruled out by D3952.
- **Cost-limited Dijkstra**: no user. The weighted `edges` field leaves
  room for it.
- **Lazy levels as a stream** (`graph.levels sources: Stream (Set v)`):
  more general, heavier proofs, no user wanting more than a fixed depth.
- **Path counting and folds over acyclic graphs**, **runs until a
  repeat**, **rounds to a fixpoint**: not reachability (D3970).
- **Union-find, cliques, keypad DP, sorting**: one each.

### 5.4 `Graph.Infinite` instead of `InfiniteGraph`

A nested name, like `Graph.Costs` (Search.sw:258) and `Graph.Index`
(Search.sw:346), so `import Std (Graph)` brings it in and it sits in the
graph folder. It reads `Graph.Infinite.fromMoves …` at a call site and
`Graph.Infinite Nat` in a signature. `InfiniteGraph` is Matt's own word
in his answer, reads as a noun phrase in signatures, and doesn't suggest
it is part of a `Graph` the way `Graph.Costs` is. D3980 asks.

## 6. Other libraries

All **[cited]**, read for this note on 5 Dec 2026:

- **Haskell, containers `Data.Graph`:** `type Graph = Array Vertex
  [Vertex]`, an array-backed adjacency list over dense integer vertices;
  `graphFromEdges` builds one from `(node, key, [key])` triples and returns
  lookup functions; `reachable :: Graph -> Vertex -> [Vertex]`. Finite by
  construction, like ours.
  <https://hackage-content.haskell.org/package/containers-0.8.1/docs/Data-Graph.html>
- **Haskell, search-algorithms:** `bfs :: (Foldable f, Ord state) =>
  (state -> f state) -> (state -> Bool) -> state -> Maybe [state]`, and
  `dfs`, `dijkstra`, `aStar` alike: implicit graphs given by a next-states
  function and a goal predicate, returning a path. Termination on infinite
  spaces is not discussed.
  <https://hackage-content.haskell.org/package/search-algorithms-0.3.5/docs/Algorithm-Search.html>
- **Rust, pathfinding:** `bfs(start, successors, success) ->
  Option<Vec<N>>` and `bfs_reach(start, successors)`, an iterator that
  "stops when there are no new nodes to visit": plain closures, no graph
  type. Infinite graphs aren't discussed; the iterator can be cut off by
  the caller.
  <https://docs.rs/pathfinding/latest/pathfinding/directed/bfs/fn.bfs.html>,
  <https://docs.rs/pathfinding/latest/pathfinding/directed/bfs/fn.bfs_reach.html>
- **Rust, petgraph:** its walkers (`Bfs::new`) need `GraphRef +
  Visitable`, and `next` needs `IntoNeighbors`; the visit module says a
  graph needs `GraphBase`, `IntoNeighbors` and `Visitable` at minimum. So
  an implicit graph can be used by implementing those traits, though the
  docs don't present that use.
  <https://docs.rs/petgraph/latest/petgraph/visit/struct.Bfs.html>,
  <https://docs.rs/petgraph/latest/petgraph/visit/index.html>
- **Lean, Mathlib `SimpleGraph`:** any vertex type `V`;
  `SimpleGraph.LocallyFinite G` is `(v : V) → Fintype (G.neighborSet v)`,
  "every vertex has a finite neighbor set", with no `Fintype V` needed;
  `SimpleGraph.Reachable G u v = Nonempty (G.Walk u v)`, equivalent to
  `Relation.ReflTransGen G.Adj`. This is the two-layer shape: walks and
  reachability on the possibly infinite graph, finiteness as an extra
  fact. Our list-valued `edges` makes every graph locally finite by
  construction.
  <https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Finite.html>,
  <https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.html>
- Not checked: fgl, Isabelle's graph libraries, Coq's.

## 7. Decisions for Matt

### Answered (5 Dec 2026, decisions page)

- **D3965** (infinite layer as a plain function, no type): **no.** Matt:
  "I'm interested in having a wrapper type for `InfiniteGraph` still for
  conceptual clarity (and the current finite `Graph` can keep its
  independent shape still)." This revision is built on that (§3.1).
- **D3966** (keep the name `Graph` for today's finite graph): **yes**, as
  recommended.

### Still open

**D3967: which operations work without a vertex list? [rec: step-limited
`breadthFirstWithin` and `reachableWithin`, and `reachableAtMost` that
gives up past a number of vertices; nothing `{Partial}`, no cost-limited
Dijkstra, until a day needs one]** Unchanged by the wrapper, except that
the operations are now methods on `InfiniteGraph` (§3.4); its names are
D3980's.
- *Problem:* without a vertex list a search must end some other way.
- *Change:* a step limit (the puzzle's "within three presses"), or a cap
  on vertices with an `Option` result that says when it was exceeded.
- *Effect:* serves 2026 d5 part 1 and 2024 d15 (removing one of fuel.md's
  five worst fuel sites), all total and provable. A `{Partial}` search
  would run but lose the proofs, and nothing in the survey needs it.

**D3980 (replaces D3968): the names. The type `InfiniteGraph v`; its
builders `InfiniteGraph.fromNeighbours neighbours`,
`InfiniteGraph.fromEdges edges`, `InfiniteGraph.fromMoves moves apply`
and `graph.toInfinite` (from a finite `Graph`); its methods
`graph.reachableWithin sources (steps := n)`,
`graph.breadthFirstWithin sources (steps := n)` and
`graph.reachableAtMost sources (vertices := n)`; and its spec
`graph.Walk`, `graph.Reachable`, `graph.ReachableWithin sources steps
vertex`? [rec: yes]**
- *Problem:* user-visible std names. D3968 named functions in namespace
  `Graph` taking a bare function; with a type they become methods, and
  the type and its builders need names.
- *Change:* `InfiniteGraph`, Matt's word (read as "possibly infinite"; its
  doc says so), rather than the nested `Graph.Infinite` (§5.4). Builders
  mirror `Graph.fromEdges` / `Graph.fromNeighbours`, plus `fromMoves` for
  "states and the moves between them". "Within n steps" for the step
  limit, as the puzzle says it; "at most n vertices" for the cap, in
  SW-6084's vertices language. Spec names the same as `Graph`'s, so
  `graph.Walk` reads the same on either type.
- *Effect:* day 5 reads `InfiniteGraph.fromMoves buttons Button.press |>
  .reachableWithin [0] (steps := 3) |> .sum`, and 2024 day 15
  `(warehouse.pushGraph direction).reachableAtMost [next] (vertices := 2 *
  warehouse.boxes.size + 1)`. Answering this starts stage 1.

**D3969: add `Graph.components` (the connected components of a finite
graph) in the same work? [rec: yes]** Unchanged by the wrapper: it is an
operation on the finite `Graph`, and needs neither `InfiniteGraph` nor the
bridge.
- *Problem:* 2024 day 12 finds its regions with a hand-written loop over
  a hand-written flood fill, both with their own proofs.
- *Change:* a std function returning each component once, proved on
  `Graph`'s walks, then day 12 moved onto it (with its fill moved onto
  `Graph.reachable`).
- *Effect:* one more survey row on std's code (13 of 29 rather than 12),
  and an operation flood-fill puzzles reach for often; about 45 agent
  minutes plus the day's migration **[estimated]**.

**D3970: a separate design note on path counting and folds over acyclic
graphs? [rec: yes, as a backlog paper lane]** Unchanged by the wrapper.
- *Problem:* the largest group of hand-written searches (5 of 22, plus
  2024 day 10's part 2: adapter arrangements, trail ratings, towel
  designs, beam timelines, bags inside bags, cave routes) counts or sums
  over paths, which no reachability operation serves.
- *Change:* a paper lane surveying those six and proposing a std shape
  (a memoised fold over a graph with a proof of acyclicity, or a
  topological order).
- *Effect:* nothing built yet; decides whether a seventh of the survey's
  searches can share one proved tool.

## 8. Not done here

- The roguelike's `Walk` (row 29) could be restated as an
  `InfiniteGraph.Walk` over open neighbours, but it would trade readable
  directions for an edge list with nothing to share: left as it is.
- 2024 d17's `candidates` (row 17): no repeats to merge, so
  `reachableWithin` would gain nothing: left as it is.
- Rows 12 part 1 and 13 are migrations onto today's `Graph`, needing no
  decision; the orchestrator files them.
- Day 5 part 2 is not redesigned: it waits on lazy natives (SW-6110 to
  SW-6113).
- 2024 d17 part 2's own fuel problem (fuel.md §2) is unrelated to graphs.

## 9. Tickets to file

Estimates are agent time, written low because past actuals ran about a
third of estimates. In order; stage 1 can start as soon as D3980 (names)
and D3967 (operations) are answered, and nothing in it depends on D3969
or D3970.

1. **`InfiniteGraph`, its spec and the step-limited search (Opus,
   60 min).** The type, `fromNeighbours`, `fromEdges`, `fromMoves`,
   `neighbours`; `Walk`, `Reachable`, `ReachableWithin` and the §3.3
   lemmas; `visitFrontier` and its lemmas generalised to an edge function
   (the `Graph` versions passing `graph.edges`, statements unchanged);
   `breadthFirstWithin`, `reachableWithin`, `reachableWithinIff`,
   `breadthFirstWithinShortest`, `reachableWithinMoves`; a test block for
   each operation. Opus because the step-limited invariant (found within
   `n` iff walked within `n`, while the engine's levels count from the
   sources) is the hard part. Guide: `docs/guide/06-namespaces-and-library.md`
   (line 520's library list) and `docs/syntax.md` if it lists std types.
   Tests: `check --std --std-dir crates/elab/src/std` on the new file and
   on Graph/Search.sw; the new test blocks by name (`task test:one --
   InfiniteGraph`) and the existing `Graph.fromNeighbours` one; the guide
   example check; `task snap:hashes` (re-record: the engine's
   generalisation changes Search.sw's hashes). Then one check of a day on
   `Graph.breadthFirst` (`Aoc.Year2024.Day18`) to catch an engine change
   that broke a caller.
2. **Day 5 part 1 onto `InfiniteGraph` (Sonnet, 20 min; for the AoC
   session).** `solvePart1` as in §3.5, `reachable` and `memReachable`
   removed, `part1Correct` reproved with its statement unchanged. Tests:
   check `Aoc.Year2026.Day05`; the day's example test by name.
3. **`reachableAtMost` and 2024 day 15 (Sonnet, 45 min).** The operation,
   `reachableAtMostSome`, `reachableAtMostNone`, `reachableAtMostOfBound`,
   a test block; `pushGraph` and `moveWide` as in §3.5, `gather` removed,
   Part2.sw's `gatherOk` and the bound restated, part 2's theorems
   unchanged in statement. Escalate to Opus if the bound (at most
   `2 × boxes + 1` reachable cells) needs an invariant the day doesn't
   already argue. Tests: the new test block, the Search.sw or InfiniteGraph
   check, `Aoc.Year2024.Day15`, `task snap:hashes`. (2024 day 15 is not in
   the AoC 2026 session's area, so this stage is an ordinary lane; if the
   orchestrator prefers, split off the day as its own 30-minute stage.)
4. **If D3969: `Graph.components` and 2024 day 12 (Sonnet, 45 min, then
   60 min for the day).** As in the first version: "each vertex in exactly
   one component, and a component is a reachable class" on a symmetric
   finite graph; day 12's fill and regions moved, Fill.sw and Regions.sw
   reproved. Independent of stages 1-3; can run beside them. Tests: the
   new test block, `Aoc.Year2024.Day12`, `task snap:hashes`.
5. **The bridge (Sonnet, 30 min; backlog, low priority).** `toInfinite`,
   `Graph.walkToInfinite`, `Graph.reachableToInfinite`,
   `Graph.walkFromEdges` (§3.6). No caller needs it yet; schedule when a
   proof crosses the two types. Tests: the Search.sw and InfiniteGraph
   checks, a test block for `toInfinite`.

`toInfinite` itself (one line) goes in stage 1 so a finite graph can use
the step-limited methods at once; only its lemmas wait for stage 5. The
migrations of §8 (2024 d10 part 1, and 2024 d12's fill if stage 4 isn't
taken) go to Sonnet as ordinary tickets, independent of these stages.
