--| Graphs whose edges have no direction: [`UndirectedGraph`], each vertex's
--| neighbours with "every edge goes both ways" built into the type, so no
--| theorem about one carries a symmetry proof.
--|
--| Build one with [`UndirectedGraph.fromEdges`] from a list of pairs, each
--| edge given once, from either end ([`UndirectedGraph.neighboursFromEdges`]),
--| and add vertices with no edges with [`UndirectedGraph.withVertices`]. Ask
--| a vertex's [`UndirectedGraph.neighbours`] (a `Set`) and
--| [`UndirectedGraph.degree`]. For std's searches it turns into a finite
--| `Graph` ([`UndirectedGraph.toGraph`], every edge costing 1), which is
--| symmetric ([`UndirectedGraph.toGraphSymmetric`]); its connected
--| components are [`UndirectedGraph.components`].
--|
--| Edges have no cost here: a search that needs costs takes a `Graph`.

--| A graph whose edges have no direction: each vertex's set of neighbours in
--| `adjacency`, and a proof that the relation is symmetric (`other` is a
--| neighbour of `vertex` exactly when `vertex` is one of `other`). Its
--| vertices are the keys of `adjacency`, so a vertex with no edges is a key
--| with an empty set ([`UndirectedGraph.withVertices`]). A vertex may be its
--| own neighbour (a self-loop).
type UndirectedGraph (v: Type) [auto ord: Ord v] = {
  adjacency: Map v (Set v),
  symmetric: ∀ (vertex other: v) => other ∈ adjacency.getOr vertex Set.empty → vertex ∈ adjacency.getOr other Set.empty
}

--| The graph with an edge between `u` and `w` for each pair `(u, w)` of
--| `edges`, each edge given once, from either end. Its vertices are the
--| vertices some edge touches; add more with [`UndirectedGraph.withVertices`].
--| O(e log e) for `e` edges ([`UndirectedGraph.neighboursFromEdges`] and
--| [`UndirectedGraph.verticesFromEdges`] are its spec).
def UndirectedGraph.fromEdges [auto ord: Ord v] (edges: List (v, v)): UndirectedGraph v := {
  adjacency = Map.fromUndirectedEdges edges,
  symmetric = vertex other held => Map.fromUndirectedEdgesSymmetric edges vertex other held
}

--| The graph with no vertices.
def UndirectedGraph.empty [auto ord: Ord v]: UndirectedGraph v :=
  { adjacency = Map.empty, symmetric = vertex other held => held.impossible }

--| The vertices of `graph`, a set: the order of a graph's vertices means
--| nothing.
def UndirectedGraph.vertices [auto ord: Ord v] (graph: UndirectedGraph v): Set v := graph.adjacency.keySet

--| The vertices joined to `vertex` by an edge: none for a vertex that isn't in
--| the graph. A vertex with a self-loop is its own neighbour. O(log n).
def UndirectedGraph.neighbours [auto ord: Ord v] (graph: UndirectedGraph v) (vertex: v): Set v :=
  graph.adjacency.getOr vertex Set.empty

--| How many distinct vertices are joined to `vertex`: a repeated edge counts
--| once, and so does a self-loop `(u, u)` (the vertex is one neighbour of
--| itself), where textbook graph theory counts a loop twice. It is the size of
--| [`UndirectedGraph.neighbours`].
def UndirectedGraph.degree [auto ord: Ord v] (graph: UndirectedGraph v) (vertex: v): Nat :=
  (graph.neighbours vertex).size

--| An edge joins `vertex` and `other`.
def UndirectedGraph.Adjacent [auto ord: Ord v] (graph: UndirectedGraph v) (vertex other: v): Prop :=
  other ∈ graph.neighbours vertex

--| The map with `vertex` added, with no neighbours if it had none.
def UndirectedGraph.addVertex [auto ord: Ord v] (adjacency: Map v (Set v)) (vertex: v): Map v (Set v) :=
  adjacency.alter vertex (neighbours => Some (neighbours.getOrElse Set.empty))

--| Adding a vertex changes nobody's neighbours.
theorem UndirectedGraph.getOrAddVertex ∀ [auto ord: Ord v] (adjacency: Map v (Set v)) (vertex other: v):
    (UndirectedGraph.addVertex adjacency vertex).getOr other Set.empty = adjacency.getOr other Set.empty :=
  match same: other == vertex with
    | True => rewrite same.read, Map.getAlter adjacency vertex (neighbours => Some (neighbours.getOrElse Set.empty))
    | False =>
      rewrite Map.getAlterOther adjacency vertex other same.read (neighbours => Some (neighbours.getOrElse Set.empty))

--| A key of the map with `vertex` added is `vertex` or an old key.
theorem UndirectedGraph.containsAddVertex ∀ [auto ord: Ord v] (adjacency: Map v (Set v)) (vertex other: v):
    ((UndirectedGraph.addVertex adjacency vertex).contains other = True)
      ↔ ((other = vertex) ∨ (adjacency.contains other = True)) :=
  match same: other == vertex with
    | True => {
      forward = _ => Inl same.read,
      backward = _ =>
        rewrite same.read, Map.getAlter adjacency vertex (neighbours => Some (neighbours.getOrElse Set.empty))
    }
    | False => {
      forward = there =>
        Inr
          (rewrite <- Map.getAlterOther adjacency vertex other same.read (neighbours =>
                Some (neighbours.getOrElse Set.empty)) then
            there),
      backward = match
        | Inl equal => Void.impossible (same.read equal)
        | Inr old =>
          rewrite Map.getAlterOther adjacency vertex other same.read (neighbours =>
                Some (neighbours.getOrElse Set.empty)) then
            old
    }

--| Adding any number of vertices changes nobody's neighbours.
theorem UndirectedGraph.getOrAddVertices ∀ [auto ord: Ord v] (vertices: List v) (adjacency: Map v (Set v)) (other: v):
    (vertices.foldLeft adjacency UndirectedGraph.addVertex).getOr other Set.empty = adjacency.getOr other Set.empty :=
  match vertices with
    | [] => byComputing
    | [vertex, ..rest] =>
      Eq.trans
        (UndirectedGraph.getOrAddVertices rest (UndirectedGraph.addVertex adjacency vertex) other)
        (UndirectedGraph.getOrAddVertex adjacency vertex other)

--| The keys after adding vertices: the old ones and the vertices added.
theorem UndirectedGraph.containsAddVertices ∀ [auto ord: Ord v] (vertices: List v)
    (adjacency: Map v (Set v)) (other: v):
    ((vertices.foldLeft adjacency UndirectedGraph.addVertex).contains other = True)
      ↔ ((other ∈ vertices) ∨ (adjacency.contains other = True)) :=
  match vertices with
    | [] => {
      forward = there => Inr there,
      backward = match
        | Inl none => none.impossible
        | Inr old => old
    }
    | [vertex, ..rest] =>
      let ih := UndirectedGraph.containsAddVertices rest (UndirectedGraph.addVertex adjacency vertex) other
      let step := UndirectedGraph.containsAddVertex adjacency vertex other
      {
        forward = there =>
          let reached := ih.forward there
          match reached with
            | Inl later => Inl (Inr later)
            | Inr added =>
              let stepped := step.forward added
              match stepped with
                | Inl same => Inl (Inl same.flipped)
                | Inr old => Inr old,
        backward = match
          | Inl (Inl same) => ih.backward (Inr (step.backward (Inl same.flipped)))
          | Inl (Inr later) => ih.backward (Inl later)
          | Inr old => ih.backward (Inr (step.backward (Inr old)))
      }

--| The graph with the `vertices` added to `graph`, each with no edges unless
--| it already had some: for the vertices an edge list leaves out
--| ([`UndirectedGraph.neighboursWithVertices`],
--| [`UndirectedGraph.verticesWithVertices`]).
def UndirectedGraph.withVertices [auto ord: Ord v] (graph: UndirectedGraph v) (vertices: List v): UndirectedGraph v := {
  adjacency = vertices.foldLeft graph.adjacency UndirectedGraph.addVertex,
  symmetric = vertex other held =>
    let old := rewrite UndirectedGraph.getOrAddVertices vertices graph.adjacency vertex at held
    rewrite UndirectedGraph.getOrAddVertices vertices graph.adjacency other then graph.symmetric vertex other old
}

test "UndirectedGraph builders" :=
  -- Edges listed once, from either end; 9 is added with no edge.
  let graph := (UndirectedGraph.fromEdges [(1, 2), (3, 1), (2, 3), (4, 1), (5, 5)]).withVertices [9, 1]
  graph.neighbours 1 |> .toList == [2, 3, 4]
    ∧ graph.neighbours 2 |> .toList == [1, 3]
    ∧ graph.neighbours 4 |> .toList == [1]
    ∧ graph.degree 1 == 3
    ∧ graph.degree 4 == 1
    ∧ graph.degree 9 == 0
    ∧ graph.degree 7 == 0
    ∧ graph.vertices.toList == [1, 2, 3, 4, 5, 9]
    ∧ (UndirectedGraph.empty: UndirectedGraph Nat).vertices.toList == []

test "UndirectedGraph self-loop and repeated edge" :=
  -- A self-loop counts once, and so does an edge given twice.
  let graph := UndirectedGraph.fromEdges [(1, 1), (1, 2), (2, 1), (1, 2)]
  graph.neighbours 1 |> .toList == [1, 2] ∧ graph.degree 1 == 2 ∧ graph.degree 2 == 1

--| A vertex is in the graph exactly when it is a key of its map.
theorem UndirectedGraph.mem ∀ [auto ord: Ord v] (graph: UndirectedGraph v) (vertex: v):
    (vertex ∈ graph.vertices) ↔ (vertex ∈ graph.adjacency) :=
  rewrite Map.containsKeySet graph.adjacency vertex then Iff.refl _

--| Whatever has an edge is a vertex.
theorem UndirectedGraph.memOfNeighbour ∀ [auto ord: Ord v] (graph: UndirectedGraph v) (vertex other: v)
    (adjacent: other ∈ graph.neighbours vertex):
    vertex ∈ graph.adjacency :=
  match found: graph.adjacency.get vertex with | Some _ => Map.containsOfGet graph.adjacency vertex _ found

-- Spec

--| The neighbours of `vertex` in the graph of `edges` are the other ends of
--| the edges at it, whichever end it was listed at.
theorem UndirectedGraph.neighboursFromEdges ∀ [auto ord: Ord v] (edges: List (v, v)) (vertex other: v):
    (other ∈ (UndirectedGraph.fromEdges edges).neighbours vertex)
      ↔ (((vertex, other) ∈ edges) ∨ ((other, vertex) ∈ edges)) :=
  Map.fromUndirectedEdgesNeighbour edges vertex other

--| The vertices of the graph of `edges` are those some edge touches.
theorem UndirectedGraph.verticesFromEdges ∀ [auto ord: Ord v] (edges: List (v, v)) (vertex: v):
    (vertex ∈ (UndirectedGraph.fromEdges edges).vertices)
      ↔ (∃ (other: v) => ((vertex, other) ∈ edges) ∨ ((other, vertex) ∈ edges)) :=
  Iff.trans (UndirectedGraph.mem (UndirectedGraph.fromEdges edges) vertex) (Map.fromUndirectedEdgesKey edges vertex)

--| Adding vertices changes nobody's neighbours.
theorem UndirectedGraph.neighboursWithVertices ∀ [auto ord: Ord v] (graph: UndirectedGraph v)
    (vertices: List v) (vertex: v):
    (graph.withVertices vertices).neighbours vertex = graph.neighbours vertex :=
  UndirectedGraph.getOrAddVertices vertices graph.adjacency vertex

--| The vertices after adding some are the old ones and the ones added.
theorem UndirectedGraph.verticesWithVertices ∀ [auto ord: Ord v] (graph: UndirectedGraph v)
    (vertices: List v) (vertex: v):
    (vertex ∈ (graph.withVertices vertices).vertices) ↔ ((vertex ∈ graph.vertices) ∨ (vertex ∈ vertices)) :=
  let held := UndirectedGraph.containsAddVertices vertices graph.adjacency vertex
  {
    forward = there =>
      let reached := held.forward ((UndirectedGraph.mem (graph.withVertices vertices) vertex).forward there)
      match reached with
        | Inl added => Inr added
        | Inr old => Inl ((UndirectedGraph.mem graph vertex).backward old),
    backward = match
      | Inl old =>
        (UndirectedGraph.mem (graph.withVertices vertices) vertex).backward
          (held.backward (Inr ((UndirectedGraph.mem graph vertex).forward old)))
      | Inr added => (UndirectedGraph.mem (graph.withVertices vertices) vertex).backward (held.backward (Inl added))
  }

--| Every edge goes both ways.
theorem UndirectedGraph.adjacentSymmetric ∀ [auto ord: Ord v] (graph: UndirectedGraph v)
    (vertex other: v) (adjacent: graph.Adjacent vertex other):
    graph.Adjacent other vertex :=
  graph.symmetric vertex other adjacent

-- Searching

--| The graph as a finite `Graph`, for std's searches: an edge from each vertex
--| to each of its neighbours, each costing 1, and the vertices in key order
--| ([`UndirectedGraph.toGraphEdge`]). Its edges go both ways
--| ([`UndirectedGraph.toGraphSymmetric`]).
def UndirectedGraph.toGraph [auto ord: Ord v] (graph: UndirectedGraph v): Graph v := {
  edges = vertex => (graph.neighbours vertex).toList.map (other => (other, 1)),
  vertices = graph.adjacency.keys,
  listed = vertex next weight edge =>
    let (Witness other (Both member same)) :=
      List.memMapElim (other => (other, 1)) (next, weight) (graph.neighbours vertex).toList edge
    let sameNext: other = next := Eq.cong Pair.fst same
    let adjacent: next ∈ graph.neighbours vertex :=
      (Set.memToList (graph.neighbours vertex) next).forward (rewrite <- sameNext then member)
    (Map.memKeys graph.adjacency next).backward
      (graph.memOfNeighbour next vertex (graph.symmetric vertex next adjacent))
}

--| The edges of `graph.toGraph` out of a vertex lead to its neighbours, each
--| costing 1.
theorem UndirectedGraph.toGraphEdge ∀ [auto ord: Ord v] (graph: UndirectedGraph v) (vertex other: v) (weight: Nat):
    ((other, weight) ∈ graph.toGraph.edges vertex) ↔ ((other ∈ graph.neighbours vertex) ∧ (weight = 1)) :=
  {
    forward = edge =>
      let (Witness neighbour (Both member same)) :=
        List.memMapElim (next => (next, 1)) (other, weight) (graph.neighbours vertex).toList edge
      let sameNext: neighbour = other := Eq.cong Pair.fst same
      let sameWeight: 1 = weight := Eq.cong Pair.snd same
      Both
        ((Set.memToList (graph.neighbours vertex) other).forward (rewrite <- sameNext then member))
        sameWeight.flipped,
    backward = (Both adjacent isOne) =>
      rewrite isOne then
        List.memMap
          (graph.neighbours vertex).toList
          other
          ((Set.memToList (graph.neighbours vertex) other).backward adjacent)
          (next => (next, 1))
  }

--| Every edge of `graph.toGraph` has an edge back: this is why components of
--| an `UndirectedGraph` need no symmetry argument.
theorem UndirectedGraph.toGraphSymmetric ∀ [auto ord: Ord v] (graph: UndirectedGraph v): graph.toGraph.Symmetric :=
  vertex next weight edge =>
    let (adjacent, _) := (UndirectedGraph.toGraphEdge graph vertex next weight).forward edge
    (
      1,
      (UndirectedGraph.toGraphEdge graph next vertex 1).backward
        (Both (UndirectedGraph.adjacentSymmetric graph vertex next adjacent) byComputing)
    )

--| The connected components of `graph`, each a set of vertices, in the order
--| of their first vertex in key order ([`Graph.components`] of
--| [`UndirectedGraph.toGraph`]). Every vertex is in exactly one
--| ([`UndirectedGraph.componentsOnce`]), and a component holds exactly the
--| vertices some walk joins to any one of its own
--| ([`UndirectedGraph.componentsClass`]).
def UndirectedGraph.components [auto ord: Ord v] (graph: UndirectedGraph v): List (Set v) := graph.toGraph.components

--| The vertices reachable from some of the `sources` by following edges
--| ([`Graph.reachable`] of [`UndirectedGraph.toGraph`]).
def UndirectedGraph.reachable [auto ord: Ord v] (graph: UndirectedGraph v) (sources: List v): Set v :=
  graph.toGraph.reachable sources

--| Every vertex is in exactly one component.
theorem UndirectedGraph.componentsOnce ∀ [auto ord: Ord v] (graph: UndirectedGraph v) (vertex: v)
    (listed: vertex ∈ graph.vertices):
    graph.components.count (component => vertex ∈ component) = 1 :=
  Graph.componentsOnce graph.toGraph
    (UndirectedGraph.toGraphSymmetric graph)
    vertex
    ((Map.memKeys graph.adjacency vertex).backward ((UndirectedGraph.mem graph vertex).forward listed))

--| A component holds exactly the vertices reachable from any one of its own.
theorem UndirectedGraph.componentsClass ∀ [auto ord: Ord v] (graph: UndirectedGraph v) (component: Set v)
    (member: component ∈ graph.components) (vertex: v)
    (inside: vertex ∈ component) (other: v):
    (other ∈ component) ↔ (graph.toGraph.Reachable [vertex] other) :=
  Graph.componentsClass graph.toGraph (UndirectedGraph.toGraphSymmetric graph) component member vertex inside other

test "UndirectedGraph components" :=
  -- 1-2-3 and 4-5 are joined; 6 stands alone; 7 joins itself.
  let graph := (UndirectedGraph.fromEdges [(2, 1), (2, 3), (4, 5), (7, 7)]).withVertices [6]
  graph.components.map .toList == [[1, 2, 3], [4, 5], [6], [7]]
    ∧ (graph.reachable [3]).toList == [1, 2, 3]
    ∧ (graph.toGraph.breadthFirst [1]).get 3 == Some 2
    ∧ (UndirectedGraph.empty: UndirectedGraph Nat).components.length == 0
