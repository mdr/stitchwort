--| Graphs that may have infinitely many vertices: each vertex's edges, and no
--| list of vertices. Each vertex still has finitely many edges, since they
--| come as a list.
--|
--| Build one with [`InfiniteGraph.fromNeighbours`] or
--| [`InfiniteGraph.fromEdges`], or turn a finite `Graph` into one with
--| [`Graph.toInfinite`]. The spec is [`InfiniteGraph.Walk`],
--| [`InfiniteGraph.Reachable`] and [`InfiniteGraph.ReachableWithin`].
--|
--| With no list of vertices, a search can't end by running out of them, so
--| the searches here end by a limit the caller gives: at most `steps` edges
--| from the sources ([`InfiniteGraph.breadthFirstWithin`],
--| [`InfiniteGraph.reachableWithin`]), or at most a number of vertices
--| reached, giving `None` past it ([`InfiniteGraph.reachableAtMost`]). They
--| share the breadth-first engine of `Graph.breadthFirst`
--| (`Graph.visitLevel`, `Graph.LevelState`).

import Relation.ReachesOf (Head, Refl)

--| A graph that may have infinitely many vertices: each vertex's edges, with
--| their costs, and no list of vertices. The searches on it end by a limit
--| the caller gives, never by running out of vertices. A finite `Graph` has
--| the same `edges`, and [`Graph.toInfinite`] keeps them.
type InfiniteGraph (v: Type) = { edges: v → List (v, Nat) }

--| A graph with each vertex's `edges` as given, costs and all.
def InfiniteGraph.fromEdges (edges: v → List (v, Nat)): InfiniteGraph v := { edges }

--| A graph from each vertex's `neighbours`: one edge to each, at a cost of 1
--| ([`InfiniteGraph.walkFromNeighbours`]). The searches here count edges, so
--| the cost matters only to a proof.
def InfiniteGraph.fromNeighbours (neighbours: v → List v): InfiniteGraph v :=
  { edges = vertex => (neighbours vertex).map (next => (next, 1)) }

--| The same edges as `graph`, without its list of vertices: for the
--| step-limited searches on a finite graph.
def Graph.toInfinite (graph: Graph v): InfiniteGraph v := { edges = graph.edges }

--| The finite graph of `graph`'s edges onto `vertices`, for the searches
--| that need a vertex list ([`InfiniteGraph.restrictToEdge`]). As with
--| [`Graph.fromEdges`], a vertex left off the list can still be searched
--| from, but no edge leads to it.
def InfiniteGraph.restrictTo [auto ord: Ord v] (graph: InfiniteGraph v) (vertices: List v): Graph v :=
  Graph.fromEdges graph.edges vertices

--| The edges of `graph.restrictTo vertices` out of a vertex are `graph`'s
--| edges onto a listed vertex.
theorem InfiniteGraph.restrictToEdge ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (vertices: List v)
    (vertex next: v) (weight: Nat):
    ((next, weight) ∈ (graph.restrictTo vertices).edges vertex)
      ↔ (((next, weight) ∈ graph.edges vertex) ∧ (next ∈ vertices)) :=
  Graph.fromEdgesEdge graph.edges vertices vertex next weight

--| The vertices one edge away from `vertex`, in the order of its edges.
def InfiniteGraph.neighbours (graph: InfiniteGraph v) (vertex: v): List v := (graph.edges vertex).map Pair.fst

test "InfiniteGraph builders" :=
  let doubling := InfiniteGraph.fromNeighbours (n => [n + 1, n * 2])
  let finite := Graph.fromNeighbours (n => [n + 1]) (0 ..< 3)
  doubling.edges 5 == [(6, 1), (10, 1)]
    ∧ doubling.neighbours 7 == [8, 14]
    ∧ (InfiniteGraph.fromEdges (n => [(n + 3, 7)])).edges 1 == [(4, 7)]
    ∧ finite.toInfinite.neighbours 1 == [2]
    ∧ finite.toInfinite.neighbours 2 == []
    ∧ (doubling.restrictTo (0 ..< 8)).edges 3 == [(4, 1), (6, 1)]
    ∧ (doubling.restrictTo (0 ..< 8)).edges 5 == [(6, 1)]

-- Walks

--| A walk in `graph.restrictTo vertices` is a walk in `graph`.
theorem InfiniteGraph.walkOfRestrictTo ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (vertices: List v) (start: v)
    (path: List (v, Nat)) (finish: v) (walked: (graph.restrictTo vertices).Walk start path finish):
    graph.Walk start path finish :=
  match path with
    | [] => walked
    | [(next, weight), ..rest] =>
      let (edge, onward) := walked
      let (kept, _) := (InfiniteGraph.restrictToEdge graph vertices start next weight).forward edge
      (kept, InfiniteGraph.walkOfRestrictTo graph vertices next rest finish onward)

--| Edges followed from `start`, each one of the edges out of the vertex
--| before it, ending at `finish`.
def InfiniteGraph.Walk (graph: InfiniteGraph v) (start: v): (path: List (v, Nat)) → (finish: v) → Prop
  | [], finish => start = finish
  | [(next, weight), ..rest], finish => ((next, weight) ∈ graph.edges start) ∧ (graph.Walk next rest finish)

--| Some walk from one of the `sources` ends at `vertex`.
def InfiniteGraph.Reachable (graph: InfiniteGraph v) (sources: List v) (vertex: v): Prop :=
  ∃ (source: v) (path: List (v, Nat)) => (source ∈ sources) ∧ graph.Walk source path vertex

--| Some walk of at most `steps` edges from one of the `sources` ends at
--| `vertex`.
def InfiniteGraph.ReachableWithin (graph: InfiniteGraph v) (sources: List v) (steps: Nat) (vertex: v): Prop :=
  ∃ (source: v) (path: List (v, Nat)) => (source ∈ sources) ∧ (path.length ≤ steps) ∧ graph.Walk source path vertex

--| A walk, then another from where it ends.
theorem InfiniteGraph.walkAppend ∀ (graph: InfiniteGraph v) (more: List (v, Nat)) (finish start: v)
    (path: List (v, Nat)) (middle: v) (walked: graph.Walk start path middle) (after: graph.Walk middle more finish):
    graph.Walk start (path ++ more) finish :=
  match path, walked with
    | [], walked => rewrite walked then after
    | [(next, weight), ..rest], (Both edge later) =>
      Both edge (InfiniteGraph.walkAppend graph more finish next rest middle later after)

--| A walk, then one more edge.
theorem InfiniteGraph.walkSnoc ∀ (graph: InfiniteGraph v) (start: v) (path: List (v, Nat)) (middle: v)
    (walked: graph.Walk start path middle) (next: v) (weight: Nat)
    (edge: (next, weight) ∈ graph.edges middle):
    graph.Walk start (path ++ [(next, weight)]) next :=
  InfiniteGraph.walkAppend graph [(next, weight)] next start path middle walked (Both edge byComputing)

--| A source is reachable.
theorem InfiniteGraph.reachableSource ∀ (graph: InfiniteGraph v) (sources: List v) (source: v)
    (member: source ∈ sources):
    graph.Reachable sources source :=
  (source, [], member, byComputing)

--| An edge out of a reachable vertex leads to a reachable one.
theorem InfiniteGraph.reachableEdge ∀ (graph: InfiniteGraph v) (sources: List v) (vertex: v)
    (reachable: graph.Reachable sources vertex) (next: v) (weight: Nat)
    (edge: (next, weight) ∈ graph.edges vertex):
    graph.Reachable sources next :=
  let (source, path, member, walked) := reachable
  (source, path ++ [(next, weight)], member, InfiniteGraph.walkSnoc graph source path vertex walked next weight edge)

--| What holds at a walk's start, and carries along every edge, holds at its
--| end.
theorem InfiniteGraph.walkKeeps ∀ (graph: InfiniteGraph v) (holds: v → Prop)
    (along: ∀ (vertex: v) => holds vertex
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → holds next) (start: v) (path: List (v, Nat))
    (finish: v) (walked: graph.Walk start path finish) (atStart: holds start):
    holds finish :=
  match path, walked with
    | [], walked => rewrite <- walked then atStart
    | [(next, weight), ..rest], (Both edge later) =>
      InfiniteGraph.walkKeeps graph holds along next rest finish later (along start atStart next weight edge)

--| The edges of `InfiniteGraph.fromNeighbours neighbours` out of a vertex
--| are its neighbours, each costing 1.
theorem InfiniteGraph.walkFromNeighbours ∀ (neighbours: v → List v) (vertex next: v) (weight: Nat):
    ((next, weight) ∈ (InfiniteGraph.fromNeighbours neighbours).edges vertex)
      ↔ ((next ∈ neighbours vertex) ∧ (weight = 1)) :=
  {
    forward = edge =>
      let (Witness neighbour (Both member same)) :=
        List.memMapElim (next => (next, 1)) (next, weight) (neighbours vertex) edge
      let sameNext: neighbour = next := Eq.cong Pair.fst same
      let sameWeight: 1 = weight := Eq.cong Pair.snd same
      Both (rewrite <- sameNext then member) (rewrite <- sameWeight),
    backward = (Both member isOne) =>
      rewrite isOne then List.memMapIntro (neighbours vertex) next member (next => (next, 1))
  }

--| A walk within some number of steps is a walk within any more.
theorem InfiniteGraph.reachableWithinMono ∀ (graph: InfiniteGraph v) (sources: List v) (steps more: Nat)
    (vertex: v) (within: graph.ReachableWithin sources steps vertex)
    (le: steps ≤ more):
    graph.ReachableWithin sources more vertex :=
  let (source, path, member, short, walked) := within
  (source, path, member, arithmetic, walked)

--| A vertex is reachable exactly when it is reachable within some number of
--| steps.
theorem InfiniteGraph.reachableIffWithin ∀ (graph: InfiniteGraph v) (sources: List v) (vertex: v):
    graph.Reachable sources vertex ↔ (∃ (steps: Nat) => graph.ReachableWithin sources steps vertex) :=
  {
    forward = (source, path, member, walked) => (path.length, source, path, member, Nat.leRefl path.length, walked),
    backward = (steps, source, path, member, short, walked) => (source, path, member, walked)
  }

--| One vertex has an edge to the other, whatever it costs.
def InfiniteGraph.Edge (graph: InfiniteGraph v) (vertex next: v): Prop :=
  ∃ (weight: Nat) => (next, weight) ∈ graph.edges vertex

--| A walk is a way along `InfiniteGraph.Edge`, in std's
--| reflexive-transitive closure.
theorem InfiniteGraph.walkReaches ∀ (graph: InfiniteGraph v) (start: v) (path: List (v, Nat))
    (finish: v) (walked: graph.Walk start path finish):
    Relation.Reaches graph.Edge start finish :=
  match path, walked with
    | [], walked => rewrite walked then Relation.reachesRefl graph.Edge finish
    | [(next, weight), ..rest], (Both edge later) =>
      Relation.reachesHead graph.Edge (Witness weight edge) (InfiniteGraph.walkReaches graph next rest finish later)

--| A way along `InfiniteGraph.Edge` is a walk.
theorem InfiniteGraph.reachesWalk ∀ (graph: InfiniteGraph v) [start finish: v]
    (way: Relation.Reaches graph.Edge start finish):
    ∃ (path: List (v, Nat)) => graph.Walk start path finish :=
  match way with
    | Refl => Witness [] byComputing
    | Head step rest =>
      let (Witness weight edge) := step
      let (Witness path walked) := InfiniteGraph.reachesWalk graph rest
      Witness [(_, weight), ..path] (Both edge walked)

--| From one source, reachable is `Relation.Reaches` of the edge relation.
theorem InfiniteGraph.reachableIffReaches ∀ (graph: InfiniteGraph v) (source vertex: v):
    graph.Reachable [source] vertex ↔ Relation.Reaches graph.Edge source vertex :=
  {
    forward = (start, path, member, walked) =>
      match member with
        | Inl same => rewrite <- same at walked then InfiniteGraph.walkReaches graph source path vertex walked
        | Inr none => none.impossible,
    backward = way =>
      let (Witness path walked) := InfiniteGraph.reachesWalk graph way
      (source, path, Inl byComputing, walked)
  }

--| A walk in the graph with one edge out of each vertex per label, to
--| `follow label vertex`, follows a sequence of the labels as long as it is.
theorem InfiniteGraph.labelsOfWalk ∀ (labels: List e) (follow: e → v → v) (start: v) (path: List (v, Nat)) (finish: v)
    (walked: (InfiniteGraph.fromNeighbours (vertex => labels.map (label => follow label vertex))).Walk start path
        finish):
    ∃ (sequence: List e) => (sequence.length = path.length)
      ∧ (sequence ⊆ labels)
      ∧ (sequence.foldLeft start (vertex label => follow label vertex) = finish) :=
  match path, walked with
    | [], walked => ([], byComputing, (label none => none.impossible), walked)
    | [(next, weight), ..rest], (Both edge later) =>
      let neighbours := vertex => labels.map (label => follow label vertex)
      let (Both neighbour isOne) := (InfiniteGraph.walkFromNeighbours neighbours start next weight).forward edge
      let (Witness label (Both offered followed)) := List.memMapElim (label => follow label start) next labels neighbour
      let (sequence, length, inLabels, ends) := InfiniteGraph.labelsOfWalk labels follow next rest finish later
      (
        [label, ..sequence],
        (rewrite length),
        (other member =>
          match member with
            | Inl same => rewrite <- same then offered
            | Inr more => inLabels other more),
        rewrite followed then ends
      )

--| Following a sequence of the labels is a walk as long as it is, in the
--| graph with one edge out of each vertex per label, to `follow label
--| vertex`.
theorem InfiniteGraph.walkOfLabels ∀ (labels: List e) (follow: e → v → v) (start: v) (sequence: List e)
    (inLabels: sequence ⊆ labels):
    ∃ (path: List (v, Nat)) => (path.length = sequence.length)
      ∧ (InfiniteGraph.fromNeighbours (vertex => labels.map (label => follow label vertex))).Walk start path
        (sequence.foldLeft start (vertex label => follow label vertex)) :=
  match sequence with
    | [] => ([], byComputing, byComputing)
    | [label, ..rest] =>
      let neighbours := vertex => labels.map (label => follow label vertex)
      let next := follow label start
      let (path, length, walked) :=
        InfiniteGraph.walkOfLabels labels follow next rest (other member => inLabels other (Inr member))
      let edge :=
        (InfiniteGraph.walkFromNeighbours neighbours start next 1).backward
          (Both
            (List.memMapIntro labels label (inLabels label (Inl byComputing)) (label => follow label start))
            byComputing)
      ([(next, 1), ..path], (rewrite length), Both edge walked)

--| In the graph with one edge out of each vertex per label, to `follow label
--| vertex`, a vertex is reachable within `steps` from `start` exactly when
--| following some sequence of at most `steps` of the labels from `start`
--| ends there. For a puzzle whose edges are its buttons or instructions:
--| the graph is `InfiniteGraph.fromNeighbours (vertex => buttons.map
--| (.press vertex))`, and the sequence is the presses.
theorem InfiniteGraph.reachableWithinLabels ∀ (labels: List e) (follow: e → v → v) (start: v) (steps: Nat) (vertex: v):
    (InfiniteGraph.fromNeighbours (vertex => labels.map (label => follow label vertex))).ReachableWithin
      [start]
      steps
      vertex
      ↔ ∃ (sequence: List e) => (sequence.length ≤ steps)
        ∧ (sequence ⊆ labels)
        ∧ (sequence.foldLeft start (vertex label => follow label vertex) = vertex) :=
  {
    forward = (source, path, member, short, walked) =>
      match member with
        | Inl same =>
          let (sequence, length, inLabels, ends) := InfiniteGraph.labelsOfWalk labels follow source path vertex walked
          (sequence, rewrite length then short, inLabels, rewrite <- same at ends then ends)
        | Inr none => none.impossible,
    backward = (sequence, short, inLabels, ends) =>
      let (path, length, walked) := InfiniteGraph.walkOfLabels labels follow start sequence inLabels
      (start, path, Inl byComputing, rewrite length then short, rewrite <- ends then walked)
  }

-- Step-limited breadth-first search

--| Breadth-first search for at most `steps` more levels: `frontier` holds
--| the vertices settled at `depth`, and the vertices their edges lead to
--| that aren't settled yet are settled at `depth + 1`. Stops early when a
--| level finds nothing new.
@[tailrec]
def InfiniteGraph.breadthFrom [auto ord: Ord v] (graph: InfiniteGraph v) (depth: Nat) (settled: Map v Nat):
    (frontier: List v) → (steps: Nat) → Map v Nat
  | [], _ => settled
  | [_, .._], 0 => settled
  | [first, ..rest], Succ fewer =>
    let visited := Graph.visitLevel graph.edges (depth + 1) [first, ..rest] settled
    graph.breadthFrom (depth + 1) visited.fst visited.snd fewer

--| The fewest edges from any of the `sources` to each vertex within `steps`
--| edges of them, found level by level: a vertex is in the map exactly when
--| some walk of at most `steps` edges from a source ends at it
--| ([`InfiniteGraph.breadthFirstWithinShortest`]). The edges' costs are
--| ignored. Each level does a map lookup, and at most one insert, per edge
--| out of the vertices the level before found.
def InfiniteGraph.breadthFirstWithin [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (steps: Nat):
    Map v Nat :=
  let start := Graph.levelSources sources
  graph.breadthFrom 0 start.fst start.snd steps

--| The vertices within `steps` edges of the `sources` (the sources
--| themselves included), whatever the edges cost:
--| [`InfiniteGraph.reachableWithinIff`] says `contains` is
--| [`InfiniteGraph.ReachableWithin`]. It is the keys of
--| [`InfiniteGraph.breadthFirstWithin`].
def InfiniteGraph.reachableWithin [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (steps: Nat): Set v :=
  (graph.breadthFirstWithin sources steps).keySet

test "InfiniteGraph.reachableWithin" :=
  let doubling := InfiniteGraph.fromNeighbours (n => [n + 1, n * 2])
  let found := doubling.breadthFirstWithin [1] (steps := 3)
  (doubling.reachableWithin [1] (steps := 0)).toList == [1]
    ∧ (doubling.reachableWithin [1] (steps := 2)).toList == [1, 2, 3, 4]
    ∧ (doubling.reachableWithin [1] (steps := 3)).toList == [1, 2, 3, 4, 5, 6, 8]
    ∧ found.get 1 == Some 0
    ∧ found.get 4 == Some 2
    ∧ found.get 8 == Some 3
    ∧ found.get 7 == None
    ∧ (doubling.reachableWithin [0, 10] (steps := 1)).toList == [0, 1, 10, 11, 20]

test "InfiniteGraph.reachableWithin on a finite graph stops early" :=
  let line := Graph.fromNeighbours (n => [n + 1]) (0 ..< 4)
  (line.toInfinite.reachableWithin [0] (steps := 1000000)).toList == [0, 1, 2, 3]

-- Its spec

--| What a step-limited breadth-first search returns, for a `reach` that
--| holds at the sources for 0 and one more along each edge: each found
--| vertex is reached for its count, at most `limit`; each source is found
--| at 0; and each edge out of a vertex found below `limit` leads to one
--| found for one more at most.
def InfiniteGraph.WithinResult [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (reach: v → Nat → Prop)
    (limit: Nat) (result: Map v Nat):
    Prop :=
  (∀ (vertex: v) (count: Nat) => result.get vertex = Some count → (reach vertex count) ∧ (count ≤ limit))
    ∧ ((∀ (source ∈ sources) => Graph.Bound result 0 source)
      ∧ (∀ (vertex: v) (count: Nat) => result.get vertex = Some count
        → count < limit
        → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → Graph.Bound result (count + 1) next))

--| The search from any level state returns what `WithinResult` says, up to
--| the level it stops at.
theorem InfiniteGraph.breadthFromCorrect ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (reach: v → Nat → Prop)
    (edgesReach: ∀ (vertex: v) (count: Nat) => reach vertex count
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (count + 1)) (depth: Nat)
    (settled: Map v Nat) (frontier: List v) (steps: Nat)
    (invariant: Graph.LevelState graph.edges sources reach depth settled frontier):
    InfiniteGraph.WithinResult graph sources reach (depth + steps) (graph.breadthFrom depth settled frontier steps) :=
  match frontier, steps with
    | [], steps =>
      let (Both settledReach (Both atFrontier (Both closedBelow sourcesBound))) := invariant
      Both
        (vertex count got =>
          let (Both reached below) := settledReach vertex count got
          Both reached arithmetic)
        (Both sourcesBound (vertex count got short next weight edge =>
          if lower: count < depth then closedBelow vertex count got lower next weight edge
          else
            let atDepth: count = depth := arithmetic [(settledReach vertex count got).right]
            Void.impossible ((atFrontier vertex).backward (rewrite <- atDepth then got))))
    | [first, ..rest], 0 =>
      let (Both settledReach (Both atFrontier (Both closedBelow sourcesBound))) := invariant
      Both
        (vertex count got =>
          let (Both reached below) := settledReach vertex count got
          Both reached arithmetic)
        (Both sourcesBound (vertex count got short => closedBelow vertex count got arithmetic))
    | [first, ..rest], Succ fewer =>
      let visited := Graph.visitLevel graph.edges (depth + 1) [first, ..rest] settled
      let kept :=
        Graph.levelKeeps graph.edges sources reach edgesReach depth settled
          [first, ..rest]
          visited.fst
          visited.snd
          byComputing
          invariant
      let result :=
        InfiniteGraph.breadthFromCorrect graph sources reach edgesReach (depth + 1) visited.fst visited.snd fewer kept
      rewrite (arithmetic: depth + Succ fewer = depth + 1 + fewer) then result

--| Step-limited breadth-first search returns what `WithinResult` says, for
--| any `reach` that holds at each source for 0 and one more along each edge.
theorem InfiniteGraph.breadthFirstWithinSteps ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (steps: Nat) (reach: v → Nat → Prop) (sourcesReach: ∀ (source ∈ sources) => reach source 0)
    (edgesReach: ∀ (vertex: v) (count: Nat) => reach vertex count
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (count + 1)):
    InfiniteGraph.WithinResult graph sources reach steps (graph.breadthFirstWithin sources steps) :=
  let start := Graph.levelSources sources
  let result :=
    InfiniteGraph.breadthFromCorrect graph sources reach edgesReach 0 start.fst start.snd steps
      (Graph.levelStart graph.edges sources reach sourcesReach)
  rewrite (arithmetic: steps = 0 + steps) then result

--| Along a walk that fits within `limit`, a search's bound grows by one per
--| edge, when each edge out of a vertex found below `limit` leads to one
--| found for one more at most.
theorem InfiniteGraph.boundWithin ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (result: Map v Nat) (limit: Nat)
    (closed: ∀ (vertex: v) (count: Nat) => result.get vertex = Some count
      → count < limit
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → Graph.Bound result (count + 1) next):
    ∀ (start: v) (count: Nat) => Graph.Bound result count start
      → ∀ (path: List (v, Nat)) (finish: v) => graph.Walk start path finish
        → count + path.length ≤ limit
        → Graph.Bound result (count + path.length) finish
  | start, count, bound, [], finish, walked, fits =>
    rewrite <- walked then
      Graph.boundWeaken result count (count + List.length ([]: List (v, Nat))) start bound arithmetic
  | start, count, bound, [(next, weight), ..rest], finish, (Both edge later), fits =>
    let (Witness found (Both got le)) := bound
    let stepped := closed start found got arithmetic next weight edge
    let along :=
      InfiniteGraph.boundWithin graph result limit closed next
        (count + 1)
        (Graph.boundWeaken result (found + 1) (count + 1) next stepped arithmetic)
        rest
        finish
        later
        arithmetic
    Graph.boundWeaken result
      (count + 1 + rest.length)
      (count + List.length [(next, weight), ..rest])
      finish
      along
      arithmetic

--| Each count step-limited breadth-first search finds is at most `steps`
--| and the length of a walk from a source, and every walk from a source of
--| at most `steps` edges ends at a vertex found for no more than its length:
--| the counts are the fewest edges.
theorem InfiniteGraph.breadthFirstWithinShortest ∀ [auto ord: Ord v] (graph: InfiniteGraph v)
    (sources: List v) (steps: Nat):
    (∀ (vertex: v) (count: Nat) => (graph.breadthFirstWithin sources steps).get vertex = Some count
      → (count ≤ steps)
        ∧ (∃ (source: v) (path: List (v, Nat)) => (source ∈ sources)
          ∧ (path.length = count)
          ∧ graph.Walk source path vertex))
      ∧ (∀ (source: v) (path: List (v, Nat)) (vertex: v) => source ∈ sources
        → graph.Walk source path vertex
        → path.length ≤ steps
        → Graph.Bound (graph.breadthFirstWithin sources steps) path.length vertex) :=
  let result := graph.breadthFirstWithin sources steps
  let reach: v → Nat → Prop := vertex count =>
    ∃ (source: v) (path: List (v, Nat)) => (source ∈ sources) ∧ (path.length = count) ∧ graph.Walk source path vertex
  let (Both settledReach (Both sourcesBound closed)) :=
    InfiniteGraph.breadthFirstWithinSteps graph sources steps reach
      (source member => (source, [], member, byComputing, byComputing))
      (vertex count (source, path, member, length, walked) next weight edge =>
        (
          source,
          path ++ [(next, weight)],
          member,
          (rewrite List.lengthSnoc path (next, weight), length),
          InfiniteGraph.walkSnoc graph source path vertex walked next weight edge
        ))
  Both
    (vertex count got =>
      let (Both reached short) := settledReach vertex count got
      Both short reached)
    (source path vertex member walked short =>
      let along :=
        InfiniteGraph.boundWithin graph result steps closed source 0
          (sourcesBound source member)
          path
          vertex
          walked
          arithmetic
      rewrite (arithmetic: path.length = 0 + path.length) then along)

--| The vertices `InfiniteGraph.reachableWithin` returns are exactly those a
--| walk of at most `steps` edges from a source ends at.
theorem InfiniteGraph.reachableWithinIff ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (steps: Nat) (vertex: v):
    (vertex ∈ graph.reachableWithin sources steps) ↔ graph.ReachableWithin sources steps vertex :=
  let result := graph.breadthFirstWithin sources steps
  let (Both found complete) := InfiniteGraph.breadthFirstWithinShortest graph sources steps
  {
    forward = there =>
      let (Witness count got) :=
        Map.getOfContains _ vertex (Eq.trans (Eq.flipped (Map.containsKeySet result vertex)) there)
      let (Both short (source, path, member, length, walked)) := found vertex count got
      (source, path, member, rewrite length then short, walked),
    backward = (source, path, member, short, walked) =>
      let (Witness count (Both got le)) := complete source path vertex member walked short
      Eq.trans (Map.containsKeySet result vertex) (Map.containsOfGet _ vertex count got)
  }

-- Search up to a number of vertices

--| Settling more vertices, or finding no more of them, brings
--| [`InfiniteGraph.atMostFrom`] closer to its end.
theorem InfiniteGraph.atMostLess ∀ (cap size more: Nat) (first: v) (rest next: List v)
    (small: Nat.leq size cap = True)
    (grew: more = size + next.length):
    Nat.LexLess (cap + 1 - more) next.length (cap + 1 - size) (List.length [first, ..rest]) :=
  match next with
    | [] =>
      let same: more = size := arithmetic
      Nat.LexLess.Second (rewrite same) arithmetic
    | [other, ..others] => Nat.LexLess.First arithmetic

--| Breadth-first search that gives up once more than `cap` vertices are
--| settled: `frontier` holds the vertices settled at `depth`. `None` when it
--| gave up, and otherwise everything settled once a level finds nothing new.
@[tailrec]
def InfiniteGraph.atMostFrom [auto ord: Ord v] (graph: InfiniteGraph v) (cap depth: Nat)
    (settled: Map v Nat) (frontier: List v):
    Option (Map v Nat)
    decreasing (cap + 1 - settled.size, frontier.length)
:=
  match small: Nat.leq settled.size cap with
    | False => None
    | True =>
      match frontier with
        | [] => Some settled
        | [first, ..rest] =>
          match found: Graph.visitLevel graph.edges (depth + 1) [first, ..rest] settled with
            | (more, next) =>
              graph.atMostFrom cap
                (depth + 1)
                more
                next
                [decreasing := InfiniteGraph.atMostLess cap settled.size more.size first rest next small
                  (Graph.visitLevelSize graph.edges (depth + 1) [first, ..rest] settled more next found)]

--| The vertices reachable from the `sources` (the sources themselves
--| included), whatever the edges cost, if there are at most `vertices` of
--| them, and `None` if there are more: [`InfiniteGraph.reachableAtMostSome`]
--| and [`InfiniteGraph.reachableAtMostNone`] say so. A caller who can list
--| every reachable vertex in `vertices` places knows the result is `Some`
--| ([`InfiniteGraph.reachableAtMostOfBound`]). The search gives up at the
--| end of the first level that passes the limit, so it ends even when
--| infinitely many vertices are reachable. It does a map lookup, and at most
--| one insert, per edge out of each vertex it expands.
def InfiniteGraph.reachableAtMost [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (vertices: Nat):
    Option (Set v) :=
  let start := Graph.levelSources sources
  (graph.atMostFrom vertices 0 start.fst start.snd).map .keySet

test "InfiniteGraph.reachableAtMost" :=
  let halving := InfiniteGraph.fromNeighbours (n => if n == 0 then [] else [n / 2, n - 1])
  let counting := InfiniteGraph.fromNeighbours (n => [n + 1])
  (halving.reachableAtMost [4] (vertices := 5)).map Set.toList == Some [0, 1, 2, 3, 4]
    ∧ (halving.reachableAtMost [4] (vertices := 4)).map Set.toList == None
    ∧ (counting.reachableAtMost [0] (vertices := 100)).map Set.toList == None
    ∧ (counting.reachableAtMost [] (vertices := 0)).map Set.toList == Some []
    ∧ (halving.reachableAtMost [0, 0] (vertices := 1)).map Set.toList == Some [0]
    ∧ (halving.reachableAtMost [0, 1] (vertices := 1)).map Set.toList == None

--| What [`InfiniteGraph.atMostFrom`] returns, for a `reach`: when it
--| finishes, at most `cap` vertices, each reached, with the sources among
--| them and every edge out of one leading to another; when it gives up, more
--| than `cap` vertices, each reached.
def InfiniteGraph.AtMostResult [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (reach: v → Prop) (cap: Nat):
    (result: Option (Map v Nat)) → Prop
  | Some found =>
    (found.size ≤ cap)
      ∧ ((∀ (vertex: v) (count: Nat) => found.get vertex = Some count → reach vertex)
        ∧ ((∀ (source ∈ sources) => Graph.Bound found 0 source)
          ∧ (∀ (vertex: v) (count: Nat) => found.get vertex = Some count
            → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → Graph.Bound found (count + 1) next)))
  | None =>
    ∃ (settled: Map v Nat) => (cap < settled.size)
      ∧ (∀ (vertex: v) (count: Nat) => settled.get vertex = Some count → reach vertex)

--| The search from any level state returns what `AtMostResult` says. The
--| level state is kept from level to level; once the frontier is empty,
--| every settled vertex is below the depth, so its edges are covered.
theorem InfiniteGraph.atMostFromCorrect ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (reach: v → Prop)
    (edgesReach: ∀ (vertex: v) => reach vertex
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next) (cap depth: Nat)
    (settled: Map v Nat) (frontier: List v)
    (invariant: Graph.LevelState graph.edges sources (vertex count => reach vertex) depth settled frontier):
    InfiniteGraph.AtMostResult graph sources reach cap (graph.atMostFrom cap depth settled frontier)
    decreasing (cap + 1 - settled.size, frontier.length)
:=
  rewrite InfiniteGraph.atMostFrom.unfold graph cap depth settled frontier then
    match small: Nat.leq settled.size cap with
      | False =>
        let (Both settledReach others) := invariant
        let over: cap < settled.size := arithmetic
        Witness settled (Both over (vertex count got => (settledReach vertex count got).left))
      | True =>
        match frontier with
          | [] =>
            let (Both settledReach (Both atFrontier (Both closedBelow sourcesBound))) := invariant
            let fits: settled.size ≤ cap := arithmetic
            (
              fits,
              vertex count got => (settledReach vertex count got).left,
              sourcesBound,
              vertex count got next weight edge =>
                if lower: count < depth then closedBelow vertex count got lower next weight edge
                else
                  let atDepth: count = depth := arithmetic [(settledReach vertex count got).right]
                  Void.impossible ((atFrontier vertex).backward (rewrite <- atDepth then got))
            )
          | [first, ..rest] =>
            match found: Graph.visitLevel graph.edges (depth + 1) [first, ..rest] settled with
              | (more, next) =>
                let kept :=
                  Graph.levelKeeps graph.edges sources
                    (vertex count => reach vertex)
                    (vertex count reached next weight edge => edgesReach vertex reached next weight edge)
                    depth
                    settled
                    [first, ..rest]
                    more
                    next
                    found
                    invariant
                InfiniteGraph.atMostFromCorrect graph sources reach edgesReach cap
                  (depth + 1)
                  more
                  next
                  kept
                  [decreasing := InfiniteGraph.atMostLess cap settled.size more.size first rest next small
                    (Graph.visitLevelSize graph.edges (depth + 1) [first, ..rest] settled more next found)]

--| [`InfiniteGraph.reachableAtMost`]'s search returns what `AtMostResult`
--| says, with reaching taken as [`InfiniteGraph.Reachable`].
theorem InfiniteGraph.atMostSearch ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (vertices: Nat):
    InfiniteGraph.AtMostResult graph sources
      (graph.Reachable sources)
      vertices
      (graph.atMostFrom vertices 0 (Graph.levelSources sources).fst (Graph.levelSources sources).snd) :=
  InfiniteGraph.atMostFromCorrect graph sources
    (graph.Reachable sources)
    (InfiniteGraph.reachableEdge graph sources)
    vertices
    0
    (Graph.levelSources sources).fst
    (Graph.levelSources sources).snd
    (Graph.levelStart graph.edges sources
      (vertex count => graph.Reachable sources vertex)
      (InfiniteGraph.reachableSource graph sources))

--| When `InfiniteGraph.reachableAtMost` returns a set, it holds exactly the
--| vertices a walk from a source ends at. Each is reached as it is settled,
--| and the finished search is closed under edges, so no walk leaves it.
theorem InfiniteGraph.reachableAtMostSome ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (vertices: Nat) (set: Set v)
    (returned: graph.reachableAtMost sources vertices = Some set) (vertex: v):
    (vertex ∈ set) ↔ graph.Reachable sources vertex :=
  let correct := InfiniteGraph.atMostSearch graph sources vertices
  match graph.atMostFrom vertices 0 (Graph.levelSources sources).fst (Graph.levelSources sources).snd with
    | Some found =>
      let same: found.keySet = set := Option.someInjective returned
      let (Both fits (Both reached (Both sourcesBound closed))) := correct
      {
        forward = there =>
          let (Witness count got) :=
            Map.getOfContains _ vertex
              (Eq.trans (Eq.flipped (Map.containsKeySet found vertex)) (rewrite <- same at there then there))
          reached vertex count got,
        backward = (source, path, member, walked) =>
          let along :=
            InfiniteGraph.boundWithin graph found path.length
              (from count got short next weight edge => closed from count got next weight edge)
              source
              0
              (sourcesBound source member)
              path
              vertex
              walked
              arithmetic
          let (Witness count (Both got le)) := along
          rewrite <- same then Eq.trans (Map.containsKeySet found vertex) (Map.containsOfGet found vertex count got)
      }

--| A set `InfiniteGraph.reachableAtMost` returns has at most `vertices`
--| vertices.
theorem InfiniteGraph.reachableAtMostSize ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (vertices: Nat) (set: Set v)
    (returned: graph.reachableAtMost sources vertices = Some set):
    set.size ≤ vertices :=
  let correct := InfiniteGraph.atMostSearch graph sources vertices
  match graph.atMostFrom vertices 0 (Graph.levelSources sources).fst (Graph.levelSources sources).snd with
    | Some found =>
      let same: found.keySet = set := Option.someInjective returned
      let (Both fits others) := correct
      let fewer := List.distinctLength set.toList found.keys (Set.toListDistinct set) (vertex member =>
        let there: vertex ∈ set := (Set.memToList set vertex).forward member
        (Map.memKeys found vertex).backward
          (Eq.trans (Eq.flipped (Map.containsKeySet found vertex)) (rewrite <- same at there then there)))
      arithmetic [Set.sizeToList set, Map.lengthKeys found]

--| When `InfiniteGraph.reachableAtMost` returns `None`, more than `vertices`
--| different vertices are reachable.
theorem InfiniteGraph.reachableAtMostNone ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (vertices: Nat)
    (gaveUp: graph.reachableAtMost sources vertices = None):
    ∃ (reached: List v) => (List.Distinct reached)
      ∧ (vertices < reached.length)
      ∧ (∀ (vertex ∈ reached) => graph.Reachable sources vertex) :=
  let correct := InfiniteGraph.atMostSearch graph sources vertices
  match graph.atMostFrom vertices 0 (Graph.levelSources sources).fst (Graph.levelSources sources).snd with
    | None =>
      let (settled, over, reached) := correct
      (
        settled.keys,
        Map.keysDistinct settled,
        rewrite Map.lengthKeys settled then over,
        vertex member =>
          let (Witness count got) := Map.getOfContains settled vertex ((Map.memKeys settled vertex).forward member)
          reached vertex count got
      )

--| When every reachable vertex is on a list of at most `vertices` places,
--| `InfiniteGraph.reachableAtMost` returns a set: giving up would find more
--| distinct reachable vertices than the list has places.
theorem InfiniteGraph.reachableAtMostOfBound ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (vertices: Nat) (listed: List v)
    (short: listed.length ≤ vertices)
    (covers: ∀ (vertex: v) => graph.Reachable sources vertex → vertex ∈ listed):
    ∃ (set: Set v) => graph.reachableAtMost sources vertices = Some set :=
  match returned: graph.reachableAtMost sources vertices with
    | Some set => Witness set byComputing
    | None =>
      let (reached, distinct, more, reachable) := InfiniteGraph.reachableAtMostNone graph sources vertices returned
      let fits := List.distinctLength reached listed distinct (vertex member => covers vertex (reachable vertex member))
      Void.impossible arithmetic

-- A bound on the reachable vertices

--| At most `vertices` different vertices are reachable from the `sources`:
--| no list of different reachable vertices is longer. It is stated over
--| lists, as `List.AtMost` is, so neither the caller nor std has to write
--| the reachable vertices down. A caller proves it from a list that covers
--| them ([`InfiniteGraph.boundedOfListed`]) or from a property the edges keep
--| and few values have ([`InfiniteGraph.boundedOfInvariant`]). With it,
--| [`InfiniteGraph.reachableAtMostOfBounded`] and `InfiniteGraph.aStarOfBound`
--| say a search limited to `vertices` never gives up.
def InfiniteGraph.Bounded (graph: InfiniteGraph v) (sources: List v) (vertices: Nat): Prop :=
  List.AtMost (vertex => graph.Reachable sources vertex) vertices

--| When every reachable vertex is on `listed`, no more vertices are
--| reachable than `listed` is long.
theorem InfiniteGraph.boundedOfListed ∀ [auto eq: DecEq v] (graph: InfiniteGraph v) (sources listed: List v)
    (covers: ∀ (vertex: v) => graph.Reachable sources vertex → vertex ∈ listed):
    graph.Bounded sources listed.length :=
  List.atMostWeaken
    (vertex => graph.Reachable sources vertex)
    (vertex => vertex ∈ listed)
    listed.length
    listed.length
    (List.atMostMem listed)
    covers
    (Nat.leRefl listed.length)

--| When `holds` is true of each source and kept by each edge, and at most
--| `vertices` values satisfy it, at most `vertices` vertices are reachable:
--| each reachable vertex satisfies `holds`.
theorem InfiniteGraph.boundedOfInvariant ∀ (graph: InfiniteGraph v) (sources: List v) (holds: v → Prop) (vertices: Nat)
    (atSources: ∀ (source ∈ sources) => holds source)
    (along: ∀ (vertex: v) => holds vertex
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → holds next)
    (few: List.AtMost holds vertices):
    graph.Bounded sources vertices :=
  List.atMostWeaken
    (vertex => graph.Reachable sources vertex)
    holds
    vertices
    vertices
    few
    (vertex (source, path, member, walked) =>
      InfiniteGraph.walkKeeps graph holds along source path vertex walked (atSources source member))
    (Nat.leRefl vertices)

--| When at most `vertices` vertices are reachable,
--| `InfiniteGraph.reachableAtMost` returns a set: giving up would find more
--| distinct reachable vertices than that.
theorem InfiniteGraph.reachableAtMostOfBounded ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (vertices: Nat) (bounded: graph.Bounded sources vertices):
    ∃ (set: Set v) => graph.reachableAtMost sources vertices = Some set :=
  match returned: graph.reachableAtMost sources vertices with
    | Some set => Witness set byComputing
    | None =>
      let (reached, distinct, more, reachable) := InfiniteGraph.reachableAtMostNone graph sources vertices returned
      let fits := bounded reached distinct reachable
      Void.impossible arithmetic

-- The total search

--| `InfiniteGraph.reachableAtMost` does not return `None` when at most
--| `vertices` vertices are reachable: giving up would find more.
theorem InfiniteGraph.reachableAtMostNotNone ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (vertices: Nat) (bounded: graph.Bounded sources vertices):
    graph.reachableAtMost sources vertices ≠ None
  | returned =>
    let (reached, distinct, more, reachable) := InfiniteGraph.reachableAtMostNone graph sources vertices returned
    let fits := bounded reached distinct reachable
    arithmetic

--| Every vertex reachable from the `sources` (the sources included), on a
--| graph with at most `vertices` of them: [`InfiniteGraph.reachableBoundedMem`]
--| says which. It is `reachableAtMost sources vertices` with the `None` case
--| ruled out by `bounded` ([`InfiniteGraph.reachableAtMostOfBounded`]), so a
--| caller has no `Option` to unwrap. The proof is erased, so what runs is the
--| same search. `bounded` is built with [`InfiniteGraph.boundedOfListed`] or
--| [`InfiniteGraph.boundedOfInvariant`].
def InfiniteGraph.reachableBounded [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (vertices: Nat) (bounded: graph.Bounded sources vertices):
    Set v :=
  (graph.reachableAtMost sources vertices).get (InfiniteGraph.reachableAtMostNotNone graph sources vertices bounded)

--| `InfiniteGraph.reachableBounded` is what `InfiniteGraph.reachableAtMost`
--| returns, when it returns a set.
theorem InfiniteGraph.reachableBoundedSome ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (vertices: Nat) (bounded: graph.Bounded sources vertices):
    graph.reachableAtMost sources vertices = Some (graph.reachableBounded sources vertices bounded) :=
  ((graph.reachableAtMost sources vertices).getSome
        (InfiniteGraph.reachableAtMostNotNone graph sources vertices bounded)
        (graph.reachableBounded sources vertices bounded)).forward byComputing

--| A vertex is in `InfiniteGraph.reachableBounded` exactly when a walk from
--| one of the `sources` ends at it.
theorem InfiniteGraph.reachableBoundedMem ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (vertices: Nat)
    (bounded: graph.Bounded sources vertices) (vertex: v):
    (vertex ∈ graph.reachableBounded sources vertices bounded) ↔ graph.Reachable sources vertex :=
  InfiniteGraph.reachableAtMostSome graph sources vertices
    (graph.reachableBounded sources vertices bounded)
    (InfiniteGraph.reachableBoundedSome graph sources vertices bounded)
    vertex

--| `InfiniteGraph.reachableBounded` has at most `vertices` vertices.
theorem InfiniteGraph.reachableBoundedSize ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (vertices: Nat) (bounded: graph.Bounded sources vertices):
    (graph.reachableBounded sources vertices bounded).size ≤ vertices :=
  InfiniteGraph.reachableAtMostSize graph sources vertices
    (graph.reachableBounded sources vertices bounded)
    (InfiniteGraph.reachableBoundedSome graph sources vertices bounded)
