--| The connected components of a finite `Graph`: [`Graph.components`] lists
--| them, for a graph whose edges each go both ways ([`Graph.Symmetric`]). Then
--| every vertex is in exactly one of them ([`Graph.componentsOnce`]), and a
--| component holds exactly the vertices some walk joins to any one of its
--| own ([`Graph.componentsClass`]).

--| Every edge goes both ways: the vertex it leads to has an edge back, at
--| whatever cost.
def Graph.Symmetric (graph: Graph v): Prop :=
  ∀ (vertex next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex
    → ∃ (back: Nat) => (vertex, back) ∈ graph.edges next

--| [`Graph.fromNeighbours`] is symmetric when each neighbour has the vertex
--| back as a neighbour, and the vertex is listed: a vertex left off the list
--| has no edge into it.
theorem Graph.symmetricFromNeighbours ∀ [auto ord: Ord v] (neighbours: v → List v) (vertices: List v)
    (back: ∀ (vertex next: v) => next ∈ neighbours vertex → (vertex ∈ neighbours next) ∧ (vertex ∈ vertices)):
    (Graph.fromNeighbours neighbours vertices).Symmetric :=
  vertex next weight edge =>
    let (neighbour, _, _) := (Graph.fromNeighboursEdge neighbours vertices vertex next weight).forward edge
    let (returns, listed) := back vertex next neighbour
    (1, (Graph.fromNeighboursEdge neighbours vertices next vertex 1).backward (returns, byComputing, listed))

-- Reachability between vertices

--| A source is reachable, by the walk with no edges.
theorem Graph.reachableSource ∀ (graph: Graph v) (sources: List v) (source: v)
    (member: source ∈ sources):
    graph.Reachable sources source :=
  (source, [], member, byComputing)

--| What is reachable from a vertex reachable from the `sources` is reachable
--| from them.
theorem Graph.reachableTrans ∀ (graph: Graph v) (sources: List v) (middle finish: v)
    (first: graph.Reachable sources middle) (second: graph.Reachable [middle] finish):
    graph.Reachable sources finish :=
  let (source, path, member, walked) := first
  let (start, more, isMiddle, after) := second
  let same: start = middle := match isMiddle with
    | Inl here => here.flipped
    | Inr none => none.impossible
  (
    source,
    path ++ more,
    member,
    Graph.walkAppend graph more finish source path middle walked (rewrite <- same then after)
  )

--| On a symmetric graph, a walk can be walked back.
theorem Graph.walkBack ∀ (graph: Graph v) (symmetric: graph.Symmetric) (start: v) (path: List (v, Nat))
    (finish: v) (walked: graph.Walk start path finish):
    graph.Reachable [finish] start :=
  match path, walked with
    | [], walked => rewrite walked then Graph.reachableSource graph [finish] finish (Inl byComputing)
    | [(next, weight), ..rest], (edge, onward) =>
      let (back, returns) := symmetric start next weight edge
      let (source, there, member, upTo) := Graph.walkBack graph symmetric next rest finish onward
      (source, there ++ [(start, back)], member, Graph.walkSnoc graph source there next upTo start back returns)

--| On a symmetric graph, reachability between two vertices goes both ways.
theorem Graph.reachableSymmetric ∀ (graph: Graph v) (symmetric: graph.Symmetric)
    (start finish: v) (reached: graph.Reachable [start] finish):
    graph.Reachable [finish] start :=
  let (source, path, member, walked) := reached
  let same: source = start := match member with
    | Inl here => here.flipped
    | Inr none => none.impossible
  Graph.walkBack graph symmetric start path finish (rewrite <- same then walked)

--| A walk from a listed vertex ends at a listed vertex.
theorem Graph.walkListed ∀ (graph: Graph v) (start: v) (path: List (v, Nat)) (finish: v)
    (listed: start ∈ graph.vertices) (walked: graph.Walk start path finish):
    finish ∈ graph.vertices :=
  match path, walked with
    | [], walked => rewrite <- walked then listed
    | [(next, weight), ..rest], (edge, onward) =>
      Graph.walkListed graph next rest finish (graph.listed start next weight edge) onward

-- Components

--| The components of the `starts` that aren't in `seen`, each start's the
--| set reachable from it, adding each to `seen` as it is found.
def Graph.componentsFrom [auto ord: Ord v] (graph: Graph v): (starts: List v) → (seen: Set v) → List (Set v)
  | [], _ => []
  | [start, ..rest], seen =>
    if start ∈ seen then graph.componentsFrom rest seen
    else
      let component := graph.reachable [start]
      [component, ..graph.componentsFrom rest (seen.union component)]

--| The connected components of a graph whose edges each go both ways
--| ([`Graph.Symmetric`]), each once: every vertex is in exactly one
--| ([`Graph.componentsOnce`]), and each is the vertices joined to any one of
--| its own ([`Graph.componentsClass`]). They come in the order of their
--| first vertex in `graph.vertices`. Each is found by [`Graph.reachable`],
--| so each vertex and edge is searched once.
--|
--| On a graph with an edge that goes only one way, each set listed is still
--| what is reachable from one vertex ([`Graph.componentsReachable`]), but
--| the sets may overlap.
def Graph.components [auto ord: Ord v] (graph: Graph v): List (Set v) := graph.componentsFrom graph.vertices Set.empty

test "Graph.components" :=
  -- Runs of three, joined along the line: 0-1-2, 3-4-5, and 6 alone, since 7 isn't listed.
  let runs :=
    Graph.fromNeighbours (n => (if n % 3 == 0 then [] else [n - 1]) ++ (if n % 3 == 2 then [] else [n + 1])) (0 ..< 7)
  runs.components.map .toList == [[0, 1, 2], [3, 4, 5], [6]]
    ∧ (Graph.fromNeighbours (n => ([]: List Nat)) [2, 1, 2]).components.map .toList == [[2], [1]]
    ∧ (Graph.fromNeighbours (n => ([]: List Nat)) ([]: List Nat)).components.length == 0

--| Each component found is what is reachable from one of the starts.
theorem Graph.componentsFromElim ∀ [auto ord: Ord v] (graph: Graph v) (component: Set v) (starts: List v) (seen: Set v)
    (member: component ∈ graph.componentsFrom starts seen):
    ∃ (start: v) => (start ∈ starts) ∧ (component = graph.reachable [start]) :=
  match starts, member with
    | [], member => member.impossible
    | [start, ..rest], member =>
      match taken: seen.contains start with
        | True =>
          let (other, inRest, same) := Graph.componentsFromElim graph component rest seen member
          (other, Inr inRest, same)
        | False =>
          match member with
            | Inl here => (start, Inl byComputing, here.flipped)
            | Inr later =>
              let (other, inRest, same) :=
                Graph.componentsFromElim graph component rest (seen.union (graph.reachable [start])) later
              (other, Inr inRest, same)

--| Each component is what is reachable from one of the graph's vertices,
--| symmetric or not.
theorem Graph.componentsReachable ∀ [auto ord: Ord v] (graph: Graph v) (component: Set v)
    (member: component ∈ graph.components):
    ∃ (start: v) => (start ∈ graph.vertices)
      ∧ (∀ (vertex: v) => (vertex ∈ component) ↔ (graph.Reachable [start] vertex)) :=
  let (start, listed, same) := Graph.componentsFromElim graph component graph.vertices Set.empty member
  (start, listed, vertex => rewrite same then Graph.reachableIff graph [start] vertex)

--| A component holds only the graph's vertices.
theorem Graph.componentsListed ∀ [auto ord: Ord v] (graph: Graph v) (component: Set v)
    (member: component ∈ graph.components) (vertex: v)
    (inside: vertex ∈ component):
    vertex ∈ graph.vertices :=
  let (start, listed, holds) := Graph.componentsReachable graph component member
  let (source, path, isStart, walked) := (holds vertex).forward inside
  let same: source = start := match isStart with
    | Inl here => here.flipped
    | Inr none => none.impossible
  Graph.walkListed graph start path vertex listed (rewrite <- same then walked)

--| On a symmetric graph, a component is a class of mutually reachable
--| vertices: from any vertex of it, the vertices reachable are exactly the
--| component (and by [`Graph.reachableSymmetric`], each of them reaches it
--| back).
theorem Graph.componentsClass ∀ [auto ord: Ord v] (graph: Graph v) (symmetric: graph.Symmetric) (component: Set v)
    (member: component ∈ graph.components) (vertex: v)
    (inside: vertex ∈ component) (other: v):
    (other ∈ component) ↔ (graph.Reachable [vertex] other) :=
  let (start, _, holds) := Graph.componentsReachable graph component member
  let toVertex := (holds vertex).forward inside
  {
    forward = there =>
      Graph.reachableTrans graph
        [vertex]
        start
        other
        (Graph.reachableSymmetric graph symmetric start vertex toVertex)
        ((holds other).forward there),
    backward = onward => (holds other).backward (Graph.reachableTrans graph [start] vertex other toVertex onward)
  }

--| A set that has every vertex reachable from one it has.
def Graph.ReachClosed [auto ord: Ord v] (graph: Graph v) (seen: Set v): Prop :=
  ∀ (vertex other: v) => vertex ∈ seen → graph.Reachable [vertex] other → other ∈ seen

--| From a closed `seen` on a symmetric graph, no two of the components found
--| hold `vertex`, and none does if `seen` holds it.
theorem Graph.componentsFromAtMost ∀ [auto ord: Ord v] (graph: Graph v) (symmetric: graph.Symmetric) (vertex: v)
    (starts: List v) (seen: Set v) (closed: graph.ReachClosed seen):
    ((graph.componentsFrom starts seen).count (component => vertex ∈ component) ≤ 1)
      ∧ (vertex ∈ seen → (graph.componentsFrom starts seen).count (component => vertex ∈ component) = 0) :=
  match starts with
    | [] => (arithmetic, has => byComputing)
    | [start, ..rest] =>
      match taken: seen.contains start with
        | True => Graph.componentsFromAtMost graph symmetric vertex rest seen closed
        | False =>
          let component := graph.reachable [start]
          let after := seen.union component
          let closedAfter: graph.ReachClosed after := from other has onward =>
            (Set.containsUnionIff seen other component).backward
              (match (Set.containsUnionIff seen from component).forward has with
                | Inl before => Inl (closed from other before onward)
                | Inr isIn =>
                  Inr
                    ((Graph.reachableIff graph [start] other).backward
                      (Graph.reachableTrans graph
                        [start]
                        from
                        other
                        ((Graph.reachableIff graph [start] from).forward isIn)
                        onward)))
          let later := Graph.componentsFromAtMost graph symmetric vertex rest after closedAfter
          rewrite List.countCons (graph.componentsFrom rest after) component (found => vertex ∈ found) then
            match here: component.contains vertex with
              | True =>
                let isIn := here.read
                (
                  arithmetic [And.right later ((Set.containsUnionIff seen vertex component).backward (Inr isIn))],
                  has =>
                    Void.impossible
                      (Bool.falseNotTrue
                        (Eq.trans taken.flipped
                          (closed vertex start has
                            (Graph.reachableSymmetric graph symmetric start vertex
                              ((Graph.reachableIff graph [start] vertex).forward isIn)))))
                )
              | False => (
                arithmetic [later.left],
                has => arithmetic [And.right later ((Set.containsUnionIff seen vertex component).backward (Inl has))]
              )

--| Each start is in `seen` or in a component found.
theorem Graph.componentsFromCovers ∀ [auto ord: Ord v] (graph: Graph v) (vertex: v) (starts: List v) (seen: Set v)
    (member: vertex ∈ starts):
    (vertex ∈ seen) ∨ (1 ≤ (graph.componentsFrom starts seen).count (component => vertex ∈ component)) :=
  match starts, member with
    | [], member => member.impossible
    | [start, ..rest], member =>
      match taken: seen.contains start with
        | True =>
          match member with
            | Inl same => Inl (rewrite <- same then taken)
            | Inr later => Graph.componentsFromCovers graph vertex rest seen later
        | False =>
          let component := graph.reachable [start]
          let after := seen.union component
          rewrite List.countCons (graph.componentsFrom rest after) component (found => vertex ∈ found) then
            let inComponent: vertex ∈ component
              → (vertex ∈ seen)
                ∨ (1
                  ≤ Bool.toNat (component.contains vertex)
                    + (graph.componentsFrom rest after).count (found => vertex ∈ found)) :=
              isIn => Inr (rewrite (isIn: component.contains vertex = True) then arithmetic)
            match member with
              | Inl same =>
                inComponent
                  (rewrite <- same then
                    (Graph.reachableIff graph [start] start).backward
                      (Graph.reachableSource graph [start] start (Inl byComputing)))
              | Inr later =>
                match Graph.componentsFromCovers graph vertex rest after later with
                  | Inl has =>
                    match (Set.containsUnionIff seen vertex component).forward has with
                      | Inl before => Inl before
                      | Inr isIn => inComponent isIn
                  | Inr found => Inr (arithmetic [found])

--| On a symmetric graph, every vertex is in exactly one component.
theorem Graph.componentsOnce ∀ [auto ord: Ord v] (graph: Graph v) (symmetric: graph.Symmetric) (vertex: v)
    (listed: vertex ∈ graph.vertices):
    graph.components.count (component => vertex ∈ component) = 1 :=
  let once :=
    Graph.componentsFromAtMost graph symmetric vertex graph.vertices Set.empty (from other has onward => cases)
  match Graph.componentsFromCovers graph vertex graph.vertices Set.empty listed with
    | Inl has => cases
    | Inr found => arithmetic [found, once.left]
