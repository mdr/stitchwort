# Possibly infinite graphs in std

**Status:** survey and design, 5 Dec 2026 (SW-6085, Opus paper lane).
Nothing is built. Asked for by Matt through the AoC session, with his
addition: "it'd be good if we could survey our Advent of Code solutions
and make sure we've got something that's fit for purpose in as many places
as possible." Builds on the AoC session's sketch (two layers sharing one
spec), on [dense-distances.md](dense-distances.md) (the `Graph.Costs` and
`Graph.Index` work, which this leaves alone) and on
[fuel.md](fuel.md) (D3952's rules for fuel, `decreasing` and `{Partial}`).
Code is as of `8bbd75769` (SW-6084's rename: vertices, not states;
`Graph.fromNeighbours`).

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
- **The change I recommend.** No new type. An infinite graph is just its
  edge function (or neighbours function), each vertex having finitely many
  by construction since they come as a `List`. The spec (`Graph.WalkBy`,
  `Graph.ReachableBy`, `Graph.ReachableWithin`) is stated once over the
  edge function, and the finite `Graph`'s `Walk` and `Reachable` become
  those at `graph.edges`, so every existing proof carries over. Two kinds
  of operation work without a vertex list and stay total: step-limited
  searches (`Graph.breadthFirstWithin`, `Graph.reachableWithin`), and a
  search that gives up, saying so, past a number of vertices
  (`Graph.reachableAtMost`, returning `Option`). Restricting to a finite
  graph stays `Graph.fromEdges` / `Graph.fromNeighbours`. No `{Partial}`
  search and no cost-limited Dijkstra until a day needs one.
- **What it should do.** Day 5 part 1 becomes
  `Graph.reachableWithin (value => buttons.map (.press value)) [0] (steps := 3) |> .sum`
  and its proof shrinks from 64 lines to about 15 **[estimated]**, through
  a generic std lemma that turns walks in a "graph of moves" into move
  sequences. 2024 day 15 loses a fuel site (one of fuel.md's five worst).
  With the optional components stage and two migrations onto today's
  `Graph`, 13 of the 29 searches would run on std's graph code, against 7
  now.
- **Decisions:** six (§7), D3965 to D3970. **Work:** four stages, about
  2.5 agent-hours in all **[estimated]** (§9).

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
| 15 | 2024 d15 `Warehouse.gather` | boxes a push moves, or a wall | hand, fuel = 2 × boxes + 1 (silent wall on running out, fuel.md §2) | closure with no vertex list to hand | Part2.sw | proposed `Graph.reachableAtMost` |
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
| 27 | 2026 d5 `reachable` (part 1) | values within three presses of 0 | hand DFS enumeration, then `.unique` | unbounded vertices, a step limit | 64 lines (`memReachable`) | proposed `Graph.reachableWithin` |
| 28 | 2026 d5 `buttonGraph` (part 2) | values reachable on a four-digit screen | std: `fromNeighbours (0 ..< 10000)` + `reachable` | finite vertex list | none | today's `Graph` |
| 29 | games/rogue `goalReachable` (Proofs/Reach.sw) | the stairs can be walked to on every level | no search: proved by construction, its own `Walk` over directions | a walk spec over open cells, no vertex list | Reach.sw | the shared spec only (`Graph.WalkBy`); not worth migrating (§8) |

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
| the infinite layer (this note) | 15, 27, and 29's statement | 3 |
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

### 3.1 The infinite layer is the edge function

An infinite graph is `edges: v → List (v, Nat)` (weighted) or
`neighbours: v → List v` (each edge costing 1). Each vertex has finitely
many edges because they come as a list; nothing else is required. There
is no new type: a record holding one function and no proof would only add
a constructor at every call site (§5.1).

The finite `Graph` is unchanged in shape. It already *is* an infinite
graph (`graph.edges`) plus a vertex list and the closure proof `listed`;
the AoC session's sketch describes exactly today's record. One
convenience is added, `graph.neighbours vertex = (graph.edges vertex).map
.fst`, so a finite graph can be handed to the neighbours-taking
operations.

### 3.2 One spec, on the edge function

Stated once over an edge function, in namespace `Graph`, with the suffix
`By` that Search.sw already uses for its function-level forms
(`Graph.BoundBy`, `Graph.SearchResultBy`):

```
def Graph.WalkBy (edges: v → List (v, Nat)) (start: v): (path: List (v, Nat)) → (finish: v) → Prop
def Graph.ReachedBy (edges: v → List (v, Nat)) (sources: List (v, Nat)) (vertex: v) (cost: Nat): Prop
def Graph.ReachableBy (edges: v → List (v, Nat)) (sources: List v) (vertex: v): Prop
def Graph.ReachableWithin (edges: v → List (v, Nat)) (sources: List v) (steps: Nat) (vertex: v): Prop :=
  ∃ (source: v) (path: List (v, Nat)) => source ∈ sources ∧ path.length ≤ steps ∧ Graph.WalkBy edges source path vertex

def Graph.unitEdges (neighbours: v → List v) (vertex: v): List (v, Nat) := (neighbours vertex).map (next => (next, 1))
```

The finite graph's notions become abbreviations, so `graph.Walk`,
`graph.Reached` and `graph.Reachable` read as today and unfold to the
shared ones by computing:

```
def Graph.Walk (graph: Graph v) (start: v) (path: List (v, Nat)) (finish: v): Prop := Graph.WalkBy graph.edges start path finish
def Graph.Reachable (graph: Graph v) (sources: List v) (vertex: v): Prop := Graph.ReachableBy graph.edges sources vertex
```

`Graph.fromNeighbours neighbours vertices` becomes
`Graph.fromEdges (Graph.unitEdges neighbours) vertices`, as it is today
under another spelling.

Lemmas on the shared spec (all over `edges`, so finite and infinite
proofs use the same ones):

- `Graph.walkByAppend`, `Graph.walkBySnoc`, `Graph.costAppend`: today's
  `walkAppend` and `walkSnoc`, restated.
- `Graph.reachableWithinMono`: more steps reach more.
- `Graph.reachableOfWithin` and `Graph.reachableIffWithin`: reachable is
  reachable within some number of steps.
- `Graph.reachableByIffReaches`: `Graph.ReachableBy edges [source] vertex`
  is `Relation.Reaches` of the edge relation, linking graphs to std's
  reflexive-transitive closure (`Relation/Relation.sw`, which 2018 d5's
  spec already uses).
- `Graph.walkByUnit`: a walk along `unitEdges neighbours` is a list of
  vertices each a neighbour of the one before, with every weight 1.
- `Graph.reachableWithinMoves`: for a graph of moves,
  `neighbours = vertex => moves.map (move => apply move vertex)`, a vertex
  is reachable within `steps` from `start` exactly when some sequence of
  at most `steps` moves, each from `moves`, takes `start` there by
  `foldLeft`. This is day 5's `memReachable` in general form, and the
  shape of most puzzle state spaces (buttons, moves, instructions).
- `Graph.walkWithin`: a walk in `Graph.fromEdges edges vertices` is a walk
  in `edges` whose vertices after the start are all listed (both ways),
  so a proof about the infinite graph transfers to its restriction.

### 3.3 Operations

| Operation | Takes | Returns | Total how | Spec |
|---|---|---|---|---|
| `Graph.breadthFirstWithin` | `neighbours`, `sources`, `(steps := n)` | `Map v Nat`, fewest edges for each vertex within `n` | structural on `steps` | `SearchResultBy` on `unitEdges`, restricted to ≤ n; shortest within n |
| `Graph.reachableWithin` | the same | `Set v` | its keys | `vertex ∈ result ↔ Graph.ReachableWithin (unitEdges neighbours) sources n vertex` |
| `Graph.reachableAtMost` | `neighbours`, `sources`, `(vertices := n)` | `Option (Set v)`: `None` when more than `n` vertices are reachable | measure: `n` minus vertices settled | `Some set` means `set` is exactly the reachable vertices; `None` means more than `n` of them are reachable |
| `Graph.fromEdges`, `Graph.fromNeighbours` (unchanged) | an edge function and a vertex list | a finite `Graph` | (the restriction) | `fromEdgesEdge`, plus `walkWithin` |
| `Graph.reachable`, `breadthFirst`, `distances` (unchanged) | a finite `Graph` | as today | as today | as today, now over the shared spec |

Notes:

- **Step-limited searches reuse the proved engine.** `breadthFrom`
  already goes level by level with a `depth` counter; `visitEdges`,
  `visitAdded`, `visitCovers` and `visitBound` speak of edge lists and a
  settled map, not the vertex list. The step-limited search recurses on
  `steps` where the finite one recurses on unsettled vertices, so most of
  its proof is shared **[checked]** (Search.sw lines 1451-1910) and
  **[inferred]**.
- **`reachableAtMost` is fuel with an explicit give-up** (fuel.md rule 3),
  but its result says exactly what running out means (more than `n`
  vertices are reachable), so a caller with a proof of a bound gets
  `Some` and a caller without one handles `None`. 2024 d15's `gather`
  becomes the reachable cells from the robot's next cell, where a box cell
  leads to the cells it would push into and a wall leads nowhere, then a
  check that no reached cell is a wall. The day proves the bound it
  already argues in a comment, and fuel.md's "running out looks like a
  wall" goes away.
- **Why not a step limit with weights.** A Dijkstra limited by total cost
  isn't total on an infinite graph with zero-cost edges (an endless chain
  of them stays under any cost). With every edge costing at least 1 a
  cost bound `c` is a step bound `c`, so `breadthFirstWithin`'s shape
  would do; no surveyed search needs it, so it is left out (§5.3).
- **Costs.** std states no `.time` for any `Graph` operation today
  **[checked]** (no `time` in Search.sw beyond comments). By the code's
  shape **[estimated]**, `breadthFirstWithin` does one map lookup and at
  most one insert per edge out of each vertex within `n - 1` steps, so
  O(E log V) over the vertices within the limit, against day 5's
  enumeration's 9^k path visits. Stating `.time` belongs with the cost
  model work, not here.

### 3.4 What the motivating example becomes

```
def solvePart1 (buttons: List Button): Nat :=
  Graph.reachableWithin (value => buttons.map (.press value)) [0] (steps := 3) |> .sum
```

(`Set.sum` exists, Set/Set.sw **[checked]**.) The proof: `values := result.toList`, distinct because a set's
list is; membership by `Graph.reachableWithinIff` then
`Graph.reachableWithinMoves`, which is the spec's `ReachableWithin`
(sequence length ≤ 3, every button offered, `showsAfter 0 sequence =
value`) up to argument order. About 15 lines **[estimated]**, and the
hand-written `reachable` with `memReachable` go.

### 3.5 How existing users and proofs move

Migration cost doesn't count (D2303), but it is small here:

- **Definitions.** No `Graph` user changes: the record, `fromEdges`,
  `fromNeighbours` and every operation keep their names and types.
- **Proofs.** `graph.Walk`, `graph.Reachable` and `graph.Reached` unfold
  to the shared forms by computing, so lemmas stated with them still
  apply. AoC's proofs name `Graph.Bound`, `Graph.cost`,
  `breadthFirstShortest`, `distancesShortest`, `boundAlong`,
  `reachableIff` and `breadthFirstCorrect` **[checked]** (grep of
  `aoc/src`), none of which changes its statement in form. If the
  elaborator doesn't see through an abbreviation somewhere (a `rewrite`
  target, say), the fix is one `unfold` at the site; stage 1 finds them by
  checking the seven days that use `Graph`.
- **Hashes.** Changing `Graph.Walk`'s definition changes its hash and
  those of everything above it: re-record the hash snapshots (stage 1).

## 4. Calls I made

Mine to make (implementation, sequencing, reversible), recorded here:

- The spec's function-level names take the `By` suffix
  (`WalkBy`, `ReachedBy`, `ReachableBy`), matching Search.sw's existing
  `BoundBy` and `SearchResultBy`; `ReachableWithin` has no suffix because
  no finite twin needs the plain name. Lemma names as in §3.2.
- The step-limited operations take `neighbours`, not weighted `edges`:
  they count edges, as `breadthFirst` does. `graph.neighbours` lets a
  finite graph use them.
- `reachableWithin` is the keys of `breadthFirstWithin`, as `reachable` is
  the keys of `breadthFirst`: one engine, one proof.
- `Graph.reachableWithinMoves` goes in std, not in day 5: puzzle state
  spaces are graphs of moves.
- No `.time` statements in this work (§3.3).
- 2024 d17's `candidates` stays as it is (no repeats to merge); the
  roguelike's `Walk` stays its own (directions read better than an edge
  list there, and it has no search to share).
- Migrations of rows 12 (part 1) and 13 onto today's `Graph` are filed as
  tickets by the orchestrator, independent of the decisions below.

## 5. Alternatives

### 5.1 A record type for the infinite layer

`type Graph.Open v = { edges: v → List (v, Nat) }` (or `InfiniteGraph`),
with `Graph` holding one plus `vertices` and `listed`, and `fromNeighbours`
returning an open graph that `.within vertices` restricts. It reads well
in a pipeline (`Graph.ofNeighbours f |> .reachableWithin [0] (steps :=
3)`) and gives the layer a name in signatures. Against it: the record
carries no invariant, so it is a function with a constructor around it;
every finite graph's edges move one projection deeper (`graph.open.edges`)
unless kept twice; and two names for the same idea. The libraries that
handle implicit graphs take plain functions (Haskell's search-algorithms,
Rust's pathfinding, §6). It serves exactly the same survey rows as the
recommendation. Not recommended (D3965).

### 5.2 `Graph` for the possibly infinite one, `FiniteGraph` for today's

Mathlib's `SimpleGraph V` allows any vertex type, finiteness being an
extra instance (§6), so mathematically "graph" doesn't imply finite. As a
library name, though, `Graph` is what 7 surveyed searches use and the
infinite layer has 2 users; renaming the common case to serve the rare
one costs every reader a longer name. Same coverage. Not recommended
(D3966).

### 5.3 What the design leaves out, and why

- **A `{Partial}` search** (`Graph.reachable` on an infinite graph, or a
  target search with no limit). It would run, but stage 1 `{Partial}`
  code is opaque to proofs (fuel.md §3), so day 5's theorem would be
  lost, and no surveyed search needs an unlimited search. Serves 0 rows
  with proofs. Add when a day needs it.
- **Fuel-taking searches with a silent result**: ruled out by D3952.
- **Cost-limited Dijkstra** (§3.3): no user.
- **Lazy levels as a stream**, `Graph.levels neighbours sources: Stream
  (Set v)`, the frontier at each depth. `reachableWithin n` is the union
  of the first `n + 1`, and "the first level holding a target" is a
  `Stream.find`. More general, and std has `Stream`, but stream proofs are
  heavier and every surveyed user wants a fixed depth. A later
  generalisation if a target search on an infinite graph turns up.
- **Path counting and folds over acyclic graphs** (5 rows and a part), **runs until a
  repeat** (3), **rounds to a fixpoint** (3): not reachability; D3970
  asks for a separate note on the first, which is the largest group.
- **Union-find, cliques, keypad DP, sorting**: one each, nothing to share.

### 5.4 Functions only, no shared spec

Add `reachableWithin` over `neighbours` with its own spec and leave
`Graph.Walk` alone. Smaller now, but a proof about a restricted graph
couldn't use one about the unrestricted one (`walkWithin`), and the
infinite and finite walks would be two definitions to keep in step.
Serves the same rows; worse end state.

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

**D3965: the infinite layer is a plain edge (or neighbours) function, not
a new type? [rec: yes]**
- *Problem:* searches with no list of vertices (day 5 part 1) can't use
  std's graphs; something has to stand for "a graph that may go on for
  ever".
- *Change:* no new type: a function giving each vertex's neighbours is
  the infinite graph. Walks and reachability are defined once on that
  function, and today's `Graph` keeps its shape, its walks being those of
  its edge function.
- *Effect:* no wrapper at call sites, every existing proof carries over,
  and a fact proved about the unbounded graph transfers to a bounded one.
  The alternative (a record type, §5.1) serves the same 3 searches with
  more names.

**D3966: keep the name `Graph` for today's finite graph? [rec: yes]**
- *Problem:* mathematically a graph may be infinite (Mathlib's is), so
  one could rename today's type `FiniteGraph` and give `Graph` to the
  general one.
- *Change:* keep `Graph` as it is; the infinite layer has no type name
  (D3965).
- *Effect:* the 7 programs using `Graph` keep the short name; the 2-3
  infinite users write `Graph.reachableWithin f …`.

**D3967: which operations work without a vertex list? [rec: step-limited
`breadthFirstWithin` and `reachableWithin`, and `reachableAtMost` that
gives up past a number of vertices; nothing `{Partial}`, no cost-limited
Dijkstra, until a day needs one]**
- *Problem:* without a vertex list a search must end some other way.
- *Change:* a step limit (the puzzle's "within three presses"), or a cap on
  vertices with an `Option` result that says when it was exceeded.
- *Effect:* serves 2026 d5 part 1 and 2024 d15 (removing one of fuel.md's
  five worst fuel sites), all total and provable. A `{Partial}` search
  would run but lose the proofs, and nothing in the survey needs it.

**D3968: the names `Graph.reachableWithin neighbours sources (steps :=
n)`, `Graph.breadthFirstWithin` (same arguments), `Graph.reachableAtMost
neighbours sources (vertices := n)`, and the spec's
`Graph.ReachableWithin`? [rec: yes]**
- *Problem:* user-visible std names.
- *Change:* "within n steps" for the step limit, matching the puzzle's own
  words and the vertices language of `fromNeighbours`; "at most n
  vertices" for the cap.
- *Effect:* day 5 reads `Graph.reachableWithin (value => buttons.map
  (.press value)) [0] (steps := 3) |> .sum`.

**D3969: add `Graph.components` (the connected components of a finite
graph) in the same work? [rec: yes]**
- *Problem:* 2024 day 12 finds its regions with a hand-written loop over
  a hand-written flood fill, both with their own proofs.
- *Change:* a std function returning each component once, proved on the
  shared spec, then day 12 moved onto it (with its fill moved onto
  `Graph.reachable`).
- *Effect:* one more survey row on std's code (13 of 29 rather than 12),
  and an operation flood-fill puzzles reach for often; about 45 agent
  minutes plus the day's migration **[estimated]**.

**D3970: a separate design note on path counting and folds over acyclic
graphs? [rec: yes, as a backlog paper lane]**
- *Problem:* the largest group of hand-written searches (5 of 22, plus
  2024 day 10's part 2: adapter arrangements, trail ratings, towel
  designs, beam timelines, bags inside bags, cave routes) counts or sums
  over paths, which no
  reachability operation serves.
- *Change:* a paper lane surveying those six and proposing a std shape
  (a memoised fold over a graph with a proof of acyclicity, or a
  topological order).
- *Effect:* nothing built yet; decides whether a seventh of the survey's
  searches can share one proved tool.

## 8. Not done here

- The roguelike's `Walk` (row 29) could be restated as `Graph.WalkBy`
  over open neighbours, but it would trade readable directions for an
  edge list with nothing to share: left as it is.
- Rows 12 part 1 and 13 are migrations onto today's `Graph`, needing no
  decision; the orchestrator files them.
- 2024 d17 part 2's own fuel problem (fuel.md §2) is unrelated to graphs.

## 9. Stages

Estimates are agent time, written low because past actuals ran about a
third of estimates.

1. **Shared spec (Opus, 30 min).** `WalkBy`, `ReachedBy`, `ReachableBy`,
   `ReachableWithin`, `unitEdges`, `graph.neighbours`; `Graph.Walk`,
   `Reached`, `Reachable` as abbreviations; lemmas of §3.2 except
   `reachableWithinMoves`; generalise the breadth-first invariants that
   don't use `vertices` to an edge function. Tests: `check --std
   --std-dir crates/elab/src/std crates/elab/src/std/Graph/Search.sw`;
   the `Graph.fromNeighbours` test block (`task test:one -- Graph`); a
   check of each day that uses `Graph`, one at a time
   (`Aoc.Year2020.Day07`, `Year2021.Day09`, `Year2021.Day15`,
   `Year2024.Day16`, `Year2024.Day18`, `Year2024.Day20`,
   `Year2026.Day05`, and `Aoc.Common`); `task snap:hashes`, re-recording
   the changed snapshots.
2. **Step-limited search and day 5 (Opus, 45 min).** `breadthFirstWithin`,
   `reachableWithin`, their correctness and shortest-within theorems,
   `reachableWithinMoves`; test blocks for each; day 5 part 1 moved, its
   `reachable` and `memReachable` removed, `part1Correct` reproved; the
   guide's library chapter (`docs/guide/06-namespaces-and-library.md`,
   which mentions `Graph`) gains the step-limited form. Tests: the new
   std test blocks by name, the Search.sw check, `Aoc.Year2026.Day05`,
   the guide's example check, `task snap:hashes`.
3. **`reachableAtMost` and 2024 day 15 (Sonnet, 30 min).** The operation
   and its two-sided spec; `gather` moved, its bound proved. Tests: the
   new test block, the Search.sw check, `Aoc.Year2024.Day15`,
   `task snap:hashes`.
4. **If D3969: `Graph.components` and 2024 day 12 (Sonnet, 45 min, then
   60 min for the day).** The operation with "each vertex in exactly one
   component, and a component is a reachable class" on a symmetric graph;
   day 12's fill and regions moved, Fill.sw and Regions.sw reproved on
   the shared spec. Tests: the new test block, `Aoc.Year2024.Day12`,
   `task snap:hashes`.

The migrations of §8 (2024 d10 part 1, and 2024 d12's fill if stage 4
isn't taken) go to Sonnet as ordinary tickets, after stage 1.
