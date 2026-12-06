# Undirected graphs in std

**Status:** design note, 6 Dec 2026 (SW-6131, Opus paper lane). Nothing is
built. Asked for by the AoC session for AoC 2026 day 6: build an
undirected graph from a list of edges, each listed once from either end;
ask a vertex's neighbours (as a `Set`) and its degree; and have the spec
`w ∈ g.neighbours u ↔ (u, w) ∈ edges ∨ (w, u) ∈ edges`. Builds on
[infinite-graphs.md](infinite-graphs.md) (D3965: `InfiniteGraph` is a
wrapper type and the finite `Graph` keeps its own shape; D3969:
`Graph.components`; D3980: vertices and edges, never states or moves).
Code is as of `68d261fee`.

Labels as in infinite-graphs.md: **[checked]** read at the file given;
**[estimated]** my reckoning, not measured; **[inferred]** my reasoning.

## 0. Summary

- **The problem.** std has directed graphs only. An undirected graph is
  built by hand: list each edge both ways round, group by the first end,
  and prove the result symmetric. 2024 day 23 does exactly this
  (`Network.bothWays`, `Network.links`) and spends most of its 223-line
  `Proofs/Links.sw` on the spec and on symmetry **[checked]**; day 6 of
  2026 needs the same again. `Graph.components` is only meaningful on a
  symmetric graph, so every theorem about components takes a
  `graph.Symmetric` proof (Components.sw **[checked]**).
- **Recommendation.** A wrapper type `UndirectedGraph v`, as D3965 did for
  `InfiniteGraph`: a map from each vertex to its set of neighbours, with
  symmetry as a field of the record, so it is proved once at the builder
  and never again. `neighbours` is a map lookup that returns a `Set`,
  `degree` its size, and `toGraph` gives std's finite `Graph` (each edge
  both ways, cost 1) for every search std already has. Components on it
  need no symmetry argument. Unweighted for now.
- **Can something land at once?** Yes: one builder that both designs
  need, `Map.fromUndirectedEdges : List (v, v) → Map v (Set v)` with its
  spec and symmetry lemmas (§4). Day 6 can use it today
  (`adjacency.getOr u Set.empty`), and the wrapper, if chosen, is built
  on it.
- **Decisions** (§6): D?1 the direction (wrapper type), D?2 the names,
  D?3 unweighted only until a day needs weights.

## 1. What exists

- `Graph v` (Graph/Search.sw:29 **[checked]**): `edges: v → List (v,
  Nat)`, `vertices: List v`, and `listed`, a proof that every edge leads
  to a listed vertex. Directed and weighted. Builders `Graph.fromEdges`
  and `Graph.fromNeighbours` take an edge *function*, not a list of
  pairs. There is no `Graph.neighbours` and no degree.
- `Graph.Symmetric` (Graph/Components.sw:9 **[checked]**): every edge has
  an edge back, at any cost. `Graph.symmetricFromNeighbours` proves it for
  a `fromNeighbours` graph whose neighbour function is symmetric.
  `Graph.components` itself takes no proof, but `componentsOnce`,
  `componentsClass`, `reachableSymmetric` and `walkBack` each take
  `(symmetric: graph.Symmetric)`.
- `InfiniteGraph v` (InfiniteGraph/InfiniteGraph.sw:24 **[checked]**):
  `{ edges: v → List (v, Nat) }`, no invariant;
  `InfiniteGraph.neighbours` returns a `List v` in edge order.
- Users of undirected graphs in `aoc/` **[checked]**: 2024 day 23
  (hand-built `Map Computer (Set Computer)`, symmetry and spec proved by
  hand), 2024 day 12 (`Graph.fromNeighbours` on the grid, then
  `Graph.components`, with `plotGraphSymmetric` proved in
  Proofs/Fill.sw), 2025 day 8 (circuits as a label map, union-find
  style; part 1 is "components after joining the first 1,000 pairs"),
  and now 2026 day 6.

## 2. Options

### 2.1 A wrapper type `UndirectedGraph v` (recommended)

```
--| A graph whose edges have no direction: each vertex's neighbours, and an
--| edge from one vertex to another exactly when there is one back.
type UndirectedGraph (v: Type) [auto ord: Ord v] = {
  adjacency: Map v (Set v),
  symmetric: ∀ (vertex other: v) =>
    other ∈ adjacency.getOr vertex Set.empty → vertex ∈ adjacency.getOr other Set.empty
}
```

- **Vertices** are the map's keys, so a vertex with no edges is a key
  with an empty set (§3, `withVertices`). `g.vertices: Set v`.
- **Neighbours** are a lookup: `g.neighbours u = adjacency.getOr u
  Set.empty`, `O(log n)`, already a `Set`. **Degree** is
  `(g.neighbours u).size`.
- **To `Graph`:** `g.toGraph: Graph v` has edges `u => (g.neighbours
  u).toList.map (w => (w, 1))` and vertices `adjacency.keys`; `listed`
  follows from symmetry (a neighbour has `u` in its own set, so it is a
  key). `UndirectedGraph.toGraphSymmetric: g.toGraph.Symmetric` is a few
  lines **[estimated]**. Through it every finite search carries over
  unchanged: `reachable`, `breadthFirst`, `distances` (all costs 1, so
  `breadthFirst` is the one to use), `Walk`, `Reachable`, and
  `toGraph.toInfinite` for the step-limited ones.
- **Components:** `g.components := g.toGraph.components`, with
  `UndirectedGraph.componentsOnce` and `componentsClass` restated without
  the `symmetric` argument (each a one-line application of the `Graph`
  theorem to `toGraphSymmetric`). `g.Reachable [u] w ↔ g.Reachable [w] u`
  holds outright.
- **Relation to the other two types:** the same pattern as D3965: its own
  record, independent of `Graph`'s shape, meeting it through one function
  (`toGraph`) and one fact (`toGraphSymmetric`). It has no infinite twin;
  a possibly infinite undirected graph is an `InfiniteGraph` whose edge
  function happens to be symmetric, and nothing in the survey needs that
  named **[inferred]**.
- **Grids stay `Graph`s.** A grid's neighbour function is symmetric and
  cheap; building a map of every cell's neighbours costs time and memory
  for nothing. 2024 day 12 keeps `Graph.fromNeighbours` plus
  `Graph.Symmetric` and `Graph.components`. A `Graph.toUndirected graph
  symmetric` (materialise the map from a symmetric `Graph`) can come later
  if a day wants `degree` on a grid; not proposed now.

What it costs: one more type and a handful of forwarding methods; two ways
to get components (with a proof, on `Graph`; without, on
`UndirectedGraph`). What it buys, in the end state: the invariant lives in
the type, so no theorem about an undirected graph ever carries a symmetry
hypothesis; `neighbours` and `degree` mean the obvious thing and cost a
lookup; signatures say "undirected", which `Graph` plus a proof doesn't.

### 2.2 Functions on `Graph`

`Graph.fromUndirectedEdges (edges: List (v, v)): Graph v` (each pair both
ways, cost 1; vertices the ends of the edges), a lemma
`Graph.fromUndirectedEdgesSymmetric`, and a general `Graph.neighbours
graph u: Set v := (graph.edges u).map Pair.fst |> .toSet` and
`Graph.degree`.

- No new type, every search works at once.
- But `graph.edges` is a function, so `neighbours` rebuilds a set from a
  list on every call (`O(d log d)`), unless the builder's closure keeps
  the map, which the `Graph` record can't expose.
- On a directed `Graph`, `neighbours` and `degree` mean out-neighbours and
  out-degree; the name is ambiguous for everything except the graphs from
  this one builder.
- Symmetry is a separate fact, so every user of components, and every
  theorem in an AoC day about an undirected graph, threads
  `Graph.fromUndirectedEdgesSymmetric edges` through by hand, as day 12
  threads `plotGraphSymmetric` today.

### 2.3 Others, declined

- **`Graph` gains a direction** (a field or a type index): changes the
  shape Matt asked to keep (D3965) and every hash above it, to serve a
  minority of graphs **[inferred]**.
- **`UndirectedGraph` as `{ graph: Graph v, symmetric: graph.Symmetric }`**:
  a wrapper with the same invariant, but `neighbours` is again a rebuilt
  set, and `Graph.Symmetric` doesn't make costs agree both ways, so it
  isn't a sound base for weighted undirected graphs later either. The
  adjacency map is the representation the users already build by hand
  (2024 day 23's `Links`).
- **Only the map builder (§4), no graph type at all:** serves day 6 and
  day 23, but components, searches and the spec of reachability would be
  rebuilt per day on top of a bare map.

### 2.4 Judged by the end state

The wrapper wins on the things that last: theorems free of a symmetry
hypothesis, `neighbours`/`degree` with one meaning and lookup cost, and the
same "own type, one bridge to `Graph`" shape Matt chose for
`InfiniteGraph`. Option 2.2's advantage, no new type, is a migration-cost
argument, which doesn't count (D2303). **Recommendation: 2.1.**

## 3. The proposed API (if D?1 is yes)

Names follow D3980 (vertices, edges) and mirror `Graph`/`InfiniteGraph`
where the meaning is the same. Specs are stated against the edge list the
graph was built from.

```
-- Building
UndirectedGraph.fromEdges [auto ord: Ord v] (edges: List (v, v)): UndirectedGraph v
UndirectedGraph.withVertices (graph: UndirectedGraph v) (vertices: List v): UndirectedGraph v
UndirectedGraph.empty: UndirectedGraph v

-- Asking
UndirectedGraph.vertices (graph: UndirectedGraph v): Set v
UndirectedGraph.neighbours (graph: UndirectedGraph v) (vertex: v): Set v
UndirectedGraph.degree (graph: UndirectedGraph v) (vertex: v): Nat   -- (graph.neighbours vertex).size
UndirectedGraph.Adjacent (graph: UndirectedGraph v) (vertex other: v): Prop  -- other ∈ graph.neighbours vertex

-- Searching
UndirectedGraph.toGraph (graph: UndirectedGraph v): Graph v
UndirectedGraph.components (graph: UndirectedGraph v): List (Set v)
UndirectedGraph.reachable (graph: UndirectedGraph v) (sources: List v): Set v
```

Spec:

```
theorem UndirectedGraph.neighboursFromEdges ∀ (edges: List (v, v)) (vertex other: v):
    (other ∈ (UndirectedGraph.fromEdges edges).neighbours vertex)
      ↔ (((vertex, other) ∈ edges) ∨ ((other, vertex) ∈ edges))
theorem UndirectedGraph.verticesFromEdges ∀ (edges: List (v, v)) (vertex: v):
    (vertex ∈ (UndirectedGraph.fromEdges edges).vertices)
      ↔ (∃ (other: v) => ((vertex, other) ∈ edges) ∨ ((other, vertex) ∈ edges))
theorem UndirectedGraph.neighboursWithVertices ∀ (graph: UndirectedGraph v) (vertices: List v) (vertex: v):
    (graph.withVertices vertices).neighbours vertex = graph.neighbours vertex
theorem UndirectedGraph.verticesWithVertices ∀ (graph: UndirectedGraph v) (vertices: List v) (vertex: v):
    (vertex ∈ (graph.withVertices vertices).vertices) ↔ ((vertex ∈ graph.vertices) ∨ (vertex ∈ vertices))
theorem UndirectedGraph.adjacentSymmetric ∀ (graph: UndirectedGraph v) (vertex other: v)
    (adjacent: graph.Adjacent vertex other): graph.Adjacent other vertex
theorem UndirectedGraph.toGraphEdge ∀ (graph: UndirectedGraph v) (vertex other: v) (weight: Nat):
    ((other, weight) ∈ graph.toGraph.edges vertex) ↔ ((other ∈ graph.neighbours vertex) ∧ (weight = 1))
theorem UndirectedGraph.toGraphSymmetric ∀ (graph: UndirectedGraph v): graph.toGraph.Symmetric
theorem UndirectedGraph.componentsOnce ∀ (graph: UndirectedGraph v) (vertex: v)
    (listed: vertex ∈ graph.vertices):
    graph.components.count (component => vertex ∈ component) = 1
theorem UndirectedGraph.componentsClass ∀ (graph: UndirectedGraph v) (component: Set v)
    (member: component ∈ graph.components) (vertex: v) (inside: vertex ∈ component) (other: v):
    (other ∈ component) ↔ (graph.toGraph.Reachable [vertex] other)
```

Calls I made (implementation, reversible):

- **Degree counts distinct neighbours**, so a repeated edge counts once
  and a self-loop `(u, u)` counts once, not twice as in textbook graph
  theory. It is what "how many neighbours" means in a puzzle, and it
  equals `neighbours.size`, which keeps the spec trivial. The doc says so.
- **`vertices` is a `Set`**, not a `List` as on `Graph`: the map's keys
  are a set already, and order means nothing in an undirected graph.
  `toGraph` lists them in key order, so `components` come in key order.
- **`neighbours` returns a `Set`** here, where `InfiniteGraph.neighbours`
  returns a `List` in edge order: an undirected graph's neighbours have no
  order and no duplicates, and the AoC session asked for a `Set`.
- **Isolated vertices** come from `withVertices` rather than a second
  argument to `fromEdges`, so the common call is `UndirectedGraph.fromEdges
  edges` and the rare one reads as what it adds.
- **No `edges` list method yet** (each edge once, in some canonical
  order): it needs `Ord` on pairs and a choice of which end comes first;
  wait for a day that asks.
- **Forwarders** only for `components` and `reachable`; everything else
  through `toGraph`, so the API doesn't double in size.
- **Migrations** (sequencing, mine): 2024 day 23 onto the type (its
  `Links` spec becomes `neighboursFromEdges`, dropping most of
  Proofs/Links.sw **[estimated]**), and 2025 day 8 part 1 onto
  `components` if that reads better than its label map (part 2 joins
  incrementally, which components don't serve). Filed as follow-ups,
  not part of the first stage.

## 4. What can land at once

One builder is needed under every option, so it prejudges nothing:

```
--| Each vertex's neighbours, from a list of undirected edges each given
--| once, from either end: an edge `(u, w)` puts `w` among `u`'s neighbours
--| and `u` among `w`'s. A vertex is a key exactly when some edge touches
--| it.
def Map.fromUndirectedEdges [auto ord: Ord v] (edges: List (v, v)): Map v (Set v)

theorem Map.fromUndirectedEdgesNeighbour ∀ [auto ord: Ord v] (edges: List (v, v)) (vertex other: v):
    (other ∈ (Map.fromUndirectedEdges edges).getOr vertex Set.empty)
      ↔ (((vertex, other) ∈ edges) ∨ ((other, vertex) ∈ edges))

theorem Map.fromUndirectedEdgesSymmetric ∀ [auto ord: Ord v] (edges: List (v, v)) (vertex other: v)
    (held: other ∈ (Map.fromUndirectedEdges edges).getOr vertex Set.empty):
    vertex ∈ (Map.fromUndirectedEdges edges).getOr other Set.empty
```

(`Symmetric` is a two-line corollary of `Neighbour`, by swapping the
disjuncts.) Implementation: fold the list with `Map.insertWith` and
`Set.union`, both ends at once, or `flatMap` both ways round and
`List.groupBy` as day 23 does; the proof goes through
`Map.getGroupBy`-style lemmas **[checked: `Map.getGroupBy` at
Map/Map.sw:1786]**. About 30-60 lines with the proof, one Sonnet lane of
30-45 min **[estimated]**.

Day 6 can use it today, before D?1 is answered:

```
let adjacency := Map.fromUndirectedEdges edges
let neighbours := u => adjacency.getOr u Set.empty
let degree := u => (neighbours u).size
```

If D?1 is yes, `UndirectedGraph.fromEdges edges = { adjacency =
Map.fromUndirectedEdges edges, symmetric = Map.fromUndirectedEdgesSymmetric
edges }`, and `neighboursFromEdges` is the `Map` lemma restated. If D?1 is
no, `Graph.fromUndirectedEdges` uses it inside its edge function. Either
way nothing is thrown away. Its name is user-visible, but on `Map` rather
than on a graph type, so it doesn't commit to D?2's names.

## 5. What carries over, and what doesn't

| Operation | On `UndirectedGraph` | How |
|---|---|---|
| reachable, breadthFirst, Walk, Reachable | yes | `toGraph` (`reachable` forwarded) |
| distances (Dijkstra) | yes, but every cost is 1 | `toGraph`; `breadthFirst` is cheaper |
| components, componentsOnce, componentsClass | yes, no symmetry argument | forwarded, theorems restated |
| step-limited searches | yes | `toGraph.toInfinite` |
| weighted undirected shortest paths | no | D?3 |
| incremental joining (2025 day 8 part 2), spanning trees | no | union-find is its own design |
| cliques, triangles (2024 day 23) | no | per-day; the type gives them `neighbours` and symmetry |

## 6. Decisions for Matt

**D?1: undirected graphs as their own type, `UndirectedGraph v`? [rec:
yes]**
- *Problem:* std only has directed graphs. Each undirected use (2024 day
  23, 2026 day 6, components on 2024 day 12) lists edges both ways round
  and proves symmetry by hand, and every theorem about components carries
  a symmetry proof.
- *Change:* a wrapper type, as for `InfiniteGraph` (D3965): each vertex's
  neighbours in a map, with "every edge goes both ways" built into the
  type. It turns into an ordinary `Graph` for all of std's searches.
- *Effect:* `neighbours` and `degree` are a lookup; components and
  reachability theorems need no symmetry argument; day 23's hand-written
  spec (most of 223 lines **[estimated]**) becomes a std lemma.
- *Options:* (a) the wrapper type (rec); (b) functions on `Graph`
  (`Graph.fromUndirectedEdges` plus a symmetry lemma each user threads
  through, `neighbours` rebuilt per call and meaning out-neighbours on
  other graphs); (c) only the map builder of §4, no graph type.
- *Either way:* §4's `Map.fromUndirectedEdges` can land now.

**D?2: the names: type `UndirectedGraph v`; builders
`UndirectedGraph.fromEdges edges` (a list of pairs) and
`graph.withVertices vertices`; methods `graph.vertices` (a `Set`),
`graph.neighbours vertex` (a `Set`), `graph.degree vertex` (distinct
neighbours, a self-loop counted once), `graph.Adjacent u w`,
`graph.toGraph`, `graph.components`, `graph.reachable sources`; and
`Map.fromUndirectedEdges edges` for §4? [rec: yes]**
- *Problem:* user-visible std names, and two meanings worth settling:
  `fromEdges` takes a list of pairs here but an edge function on
  `Graph`/`InfiniteGraph`; `degree` with a self-loop.
- *Change:* names in D3980's vertices-and-edges terms, mirroring the
  other two types. A list of pairs is what "edges" means for an
  undirected graph, so `fromEdges` keeps the word rather than inventing
  `fromPairs`. Alternatives: `UndirectedGraph.fromPairs`, or
  `Graph.Undirected` nested as D3980 considered for the infinite one
  (§5.4 there; Matt chose the top-level name).
- *Effect:* day 6 reads `let network := UndirectedGraph.fromEdges
  connections` then `network.degree computer`, `network.neighbours
  computer`, `network.components`.

**D?3: unweighted only, until a day needs weighted undirected edges?
[rec: yes]**
- *Problem:* `Graph` carries a cost on each edge; an undirected graph
  could too, with the cost the same both ways.
- *Change:* none now: every edge costs 1 when turned into a `Graph`. A
  weighted version would hold `Map v (Map v Nat)` with costs equal both
  ways, added when a puzzle needs shortest paths over undirected weighted
  edges.
- *Effect:* a smaller first stage serving every current user (day 6, day
  23, day 12's components, day 8 part 1); the representation can grow
  weights later without changing `neighbours` or `degree`.

## 7. Tickets to file (if answered as recommended)

1. **Now, independent of D?1:** `Map.fromUndirectedEdges` with
   `Neighbour` and `Symmetric` lemmas and a test (Sonnet, 30-45 min
   **[estimated]**).
2. **After D?1/D?2:** `UndirectedGraph` in
   `crates/elab/src/std/Graph/Undirected.sw`: type, builders, methods,
   `toGraph`, `toGraphSymmetric`, components theorems without the
   hypothesis, tests; guide and `docs/syntax.md` lines for the new std
   type (Sonnet, about 60 min **[estimated]**).
3. Follow-ups: 2024 day 23 onto it; 2025 day 8 part 1 onto `components`
   if it reads better; 2026 day 6 onto it if it landed on §4's map first.
