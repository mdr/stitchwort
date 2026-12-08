--| Shortest paths in a graph given by each vertex's edges and their costs:
--| Dijkstra's algorithm (`Graph.distances`), and breadth-first search with a
--| plain queue for graphs whose edges each cost 1 (`Graph.breadthFirst`).
--|
--| Both are proved against one spec, `Graph.SearchResult`: each vertex found
--| is reached for its cost, by whatever notion of reaching the caller gives,
--| each source is found for no more than its starting cost, and each edge
--| out of a found vertex leads to one found for no more than the two costs
--| together. With reaching taken as walking the graph's edges from a source
--| (`Graph.Reached`), that is `Graph.Shortest`: each cost found is a walk's,
--| and no walk costs less ([`Graph.distancesShortest`],
--| [`Graph.breadthFirstShortest`]). [`Graph.boundAlong`] turns the spec into
--| bounds along any walk, for proofs about a program's own paths.
--|
--| [`Graph.fromEdges`] builds a graph from an edge function and a list of
--| vertices with nothing to prove, and [`Graph.reachable`] returns the vertices
--| reachable from some sources, whatever the edges cost. For a graph whose
--| edges each go both ways, [`Graph.components`] lists its connected
--| components.
--|
--| Both searches end without fuel because every edge leads to one of the
--| graph's listed `vertices`: each round settles one more of them, or shrinks
--| the queue. A graph with no such list, whose vertices may be infinitely
--| many, is an `InfiniteGraph`, searched within a number of steps or up to a
--| number of vertices instead.

--| A graph for a shortest-path search: each vertex's edges, with their costs,
--| and a list of vertices that every edge leads to.
type Graph (v: Type) = {
  edges: v → List (v, Nat),
  vertices: List v,
  listed: ∀ (vertex next: v) (weight: Nat) => (next, weight) ∈ edges vertex → next ∈ vertices
}

--| Builds a graph from `edges` and a list of `vertices`, keeping only the edges
--| whose target is on `vertices`, so nothing needs proving: every kept edge
--| leads to a listed vertex by construction. A vertex the list leaves out is
--| still searchable as a source, but no edge leads into it; to keep every
--| edge, list every vertex an edge can lead to; [`Graph.fromEdgesEdge`] says
--| exactly which edges stay. Each lookup of a vertex's edges filters
--| `edges vertex` against a set of `vertices` built once.
def Graph.fromEdges [auto ord: Ord v] (edges: v → List (v, Nat)) (vertices: List v): Graph v :=
  let known := vertices.toSet
  {
    edges = vertex => (edges vertex).filter (.fst ∈ known),
    vertices,
    listed = vertex next weight edge => (Set.containsFromListIff vertices next).forward (List.memFilter _ _ edge).right
  }

--| The edges of `Graph.fromEdges edges vertices` out of a vertex are those of
--| `edges` that lead to a listed vertex.
theorem Graph.fromEdgesEdge ∀ [auto ord: Ord v] (edges: v → List (v, Nat)) (vertices: List v)
    (vertex next: v) (weight: Nat):
    ((next, weight) ∈ (Graph.fromEdges edges vertices).edges vertex)
      ↔ (((next, weight) ∈ edges vertex) ∧ (next ∈ vertices)) :=
  {
    forward = edge =>
      let (Both inEdges kept) := List.memFilter _ _ edge
      Both inEdges ((Set.containsFromListIff vertices next).forward kept),
    backward = (Both inEdges listed) =>
      List.memFilterIntro (edges vertex) _ inEdges ((Set.containsFromListIff vertices next).backward listed)
  }

--| A graph from each vertex's `neighbours`, the vertices one edge away at a
--| cost of 1, keeping only the edges onto `vertices` as [`Graph.fromEdges`]
--| does ([`Graph.fromNeighboursEdge`]). For `Graph.reachable` and
--| `Graph.breadthFirst`, which count edges rather than costs.
def Graph.fromNeighbours [auto ord: Ord v] (neighbours: v → List v) (vertices: List v): Graph v :=
  Graph.fromEdges (vertex => (neighbours vertex).map (next => (next, 1))) vertices

--| The edges of `Graph.fromNeighbours neighbours vertices` out of a vertex are
--| its neighbours that are listed, each costing 1.
theorem Graph.fromNeighboursEdge ∀ [auto ord: Ord v] (neighbours: v → List v) (vertices: List v)
    (vertex next: v) (weight: Nat):
    ((next, weight) ∈ (Graph.fromNeighbours neighbours vertices).edges vertex)
      ↔ ((next ∈ neighbours vertex) ∧ (weight = 1) ∧ (next ∈ vertices)) :=
  let edges := Graph.fromEdgesEdge (vertex => (neighbours vertex).map (next => (next, 1))) vertices vertex next weight
  {
    forward = edge =>
      let (Both mapped listed) := edges.forward edge
      let Witness neighbour (Both member same) :=
        List.memMapElim (next => (next, 1)) (next, weight) (neighbours vertex) mapped
      let sameNext: neighbour = next := Eq.cong Pair.fst same
      let sameWeight: 1 = weight := Eq.cong Pair.snd same
      (rewrite <- sameNext then member, (rewrite <- sameWeight), listed),
    backward = (member, isOne, listed) =>
      edges.backward (Both (rewrite isOne then List.memMap (neighbours vertex) next member (next => (next, 1))) listed)
  }

test "Graph.fromNeighbours" :=
  let graph := Graph.fromNeighbours (n => [n + 1, n * 3]) (0 ..< 10)
  graph.edges 2 == [(3, 1), (6, 1)]
    ∧ graph.edges 4 == [(5, 1)]
    ∧ (graph.reachable [1]).toList == [1, 2, 3, 4, 5, 6, 7, 8, 9]

-- Walks

--| Edges followed from `start`, each one of the edges out of the vertex before
--| it, ending at `finish`.
def Graph.Walk (graph: Graph v) (start: v): (path: List (v, Nat)) → (finish: v) → Prop
  | [], finish => start = finish
  | [(next, weight), ..rest], finish => ((next, weight) ∈ graph.edges start) ∧ (graph.Walk next rest finish)

--| What a walk's edges cost together.
def Graph.cost (path: List (v, Nat)): Nat := path.sumBy Pair.snd

theorem Graph.costNil: Graph.cost ([]: List (v, Nat)) = 0 := byComputing

theorem Graph.costCons ∀ (next: v) (weight: Nat) (rest: List (v, Nat)):
    Graph.cost [(next, weight), ..rest] = weight + Graph.cost rest :=
  List.sumByCons rest (next, weight) Pair.snd

theorem Graph.costAppend ∀ (path more: List (v, Nat)): Graph.cost (path ++ more) = Graph.cost path + Graph.cost more :=
  List.sumByAppend path more Pair.snd

--| A walk, then another from where it ends.
theorem Graph.walkAppend ∀ (graph: Graph v) (more: List (v, Nat)) (finish start: v) (path: List (v, Nat)) (middle: v)
    (walked: graph.Walk start path middle) (after: graph.Walk middle more finish):
    graph.Walk start (path ++ more) finish :=
  match path, walked with
    | [], walked => rewrite walked then after
    | [(next, weight), ..rest], (Both edge later) =>
      Both edge (Graph.walkAppend graph more finish next rest middle later after)

--| A walk, then one more edge.
theorem Graph.walkSnoc ∀ (graph: Graph v) (start: v) (path: List (v, Nat)) (middle: v)
    (walked: graph.Walk start path middle) (next: v) (weight: Nat)
    (edge: (next, weight) ∈ graph.edges middle):
    graph.Walk start (path ++ [(next, weight)]) next :=
  Graph.walkAppend graph [(next, weight)] next start path middle walked (Both edge byComputing)

--| Some walk from a source ends at `vertex`, costing `cost` with the
--| source's starting cost.
def Graph.Reached (graph: Graph v) (sources: List (v, Nat)) (vertex: v) (cost: Nat): Prop := Exists v (source =>
  Exists Nat (start =>
    Exists (List (v, Nat)) (path =>
      ((source, start) ∈ sources) ∧ ((graph.Walk source path vertex) ∧ (start + Graph.cost path = cost)))))

theorem Graph.reachedSources ∀ (graph: Graph v) (sources: List (v, Nat)) (source: v) (start: Nat)
    (member: (source, start) ∈ sources):
    graph.Reached sources source start :=
  Witness source (Witness start (Witness [] (Both member (Both byComputing (arithmetic: start + 0 = start)))))

theorem Graph.reachedEdges ∀ (graph: Graph v) (sources: List (v, Nat)) (vertex: v) (cost: Nat)
    (reached: graph.Reached sources vertex cost) (next: v) (weight: Nat)
    (edge: (next, weight) ∈ graph.edges vertex):
    graph.Reached sources next (cost + weight) :=
  Exists.elim reached (source rest =>
    Exists.elim rest (start rest2 =>
      Exists.elim rest2 (path parts =>
        let (Both member (Both walked costs)) := parts
        Witness source
          (Witness start
            (Witness
              (path ++ [(next, weight)])
              (Both member
                (Both
                  (Graph.walkSnoc graph source path vertex walked next weight edge)
                  (rewrite Graph.costAppend path [(next, weight)],
                      Graph.costCons next weight [],
                      Graph.costNil [v := v] then
                    arithmetic [costs]))))))))

-- The spec

--| `vertex` is settled for no more than `cost`.
def Graph.Bound [auto ord: Ord v] (settled: Map v Nat) (cost: Nat) (vertex: v): Prop :=
  Exists Nat (found => (settled.get vertex = Some found) ∧ (found ≤ cost))

--| A bound still holds for a larger cost.
theorem Graph.boundWeaken ∀ [auto ord: Ord v] (settled: Map v Nat) (cost more: Nat) (vertex: v)
    (bound: Graph.Bound settled cost vertex)
    (le: cost ≤ more):
    Graph.Bound settled more vertex :=
  Exists.elim bound (found both => Witness found (Both both.left (arithmetic [both.right, le])))

--| What a search returns, for a `reach` that holds at the sources and along every edge.
--| Each settled vertex is reached for its cost, each source is settled for no
--| more than its starting cost, and each edge out of a settled vertex leads to
--| one settled for no more than the two together.
def Graph.SearchResult [auto ord: Ord v] (graph: Graph v) (sources: List (v, Nat))
    (reach: v → Nat → Prop) (result: Map v Nat):
    Prop :=
  (∀ (vertex: v) (cost: Nat) => result.get vertex = Some cost → reach vertex cost)
    ∧ ((∀ (source: v) (start: Nat) => (source, start) ∈ sources → Graph.Bound result start source)
      ∧ (∀ (vertex: v) (cost: Nat) => result.get vertex = Some cost
        → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → Graph.Bound result (cost + weight) next))

--| Along any walk, a search's bound grows by no more than the walk's cost.
theorem Graph.boundAlong ∀ [auto ord: Ord v] (graph: Graph v) (result: Map v Nat)
    (closed: ∀ (vertex: v) (cost: Nat) => result.get vertex = Some cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → Graph.Bound result (cost + weight) next):
    ∀ (start: v) (cost: Nat) => Graph.Bound result cost start
      → ∀ (path: List (v, Nat)) (finish: v) => graph.Walk start path finish
        → Graph.Bound result (cost + Graph.cost path) finish
  | start, cost, bound, [], finish, walked =>
    rewrite <- walked then
      Graph.boundWeaken result cost (cost + Graph.cost ([]: List (v, Nat))) start bound (arithmetic)
  | start, cost, bound, [(next, weight), ..rest], finish, (Both edge later) => Exists.elim bound (found both =>
    let stepped := closed start found both.left next weight edge
    let along :=
      Graph.boundAlong graph result closed next
        (cost + weight)
        (Graph.boundWeaken result (found + weight) (cost + weight) next stepped (arithmetic [both.right]))
        rest
        finish
        later
    Graph.boundWeaken result
      (cost + weight + Graph.cost rest)
      (cost + Graph.cost [(next, weight), ..rest])
      finish
      along
      (rewrite Graph.costCons next weight rest then arithmetic))

--| Each cost found is a walk's from a source, and no walk from a source
--| costs less.
def Graph.Shortest [auto ord: Ord v] (graph: Graph v) (sources: List (v, Nat)) (result: Map v Nat): Prop :=
  (∀ (vertex: v) (cost: Nat) => result.get vertex = Some cost → graph.Reached sources vertex cost)
    ∧ (∀ (source: v) (start: Nat) => (source, start) ∈ sources
      → ∀ (path: List (v, Nat)) (vertex: v) => graph.Walk source path vertex
        → Graph.Bound result (start + Graph.cost path) vertex)

theorem Graph.shortestOfResult ∀ [auto ord: Ord v] (graph: Graph v) (sources: List (v, Nat)) (result: Map v Nat)
    (correct: Graph.SearchResult graph sources (graph.Reached sources) result):
    Graph.Shortest graph sources result :=
  let (Both reachedAll (Both sourcesBound closed)) := correct
  Both reachedAll (source start member path vertex walked =>
    Graph.boundAlong graph result closed source start (sourcesBound source start member) path vertex walked)

--| The vertices of `universe` not settled yet.
def Graph.unsettledIn [auto ord: Ord v] (universe: List v) (settled: Map v Nat): Nat :=
  universe.count (vertex => vertex ∉ settled)

--| Settling more, including a vertex of `universe` not settled before,
--| leaves fewer unsettled.
theorem Graph.unsettledFewer ∀ [auto ord: Ord v] (universe: List v) (settled more: Map v Nat)
    (grows: settled ⊆ more) (vertex: v)
    (member: vertex ∈ universe)
    (fresh: settled.contains vertex = False)
    (now: vertex ∈ more):
    Graph.unsettledIn universe more < Graph.unsettledIn universe settled :=
  List.countLtMem universe
    (other => other ∉ more)
    (other => other ∉ settled)
    (other inside kept =>
      match there: settled.contains other with
        | True => rewrite grows other there at kept then kept
        | False => byComputing)
    vertex
    member
    (rewrite fresh)
    (rewrite now)

-- Cost tables

--| A table of costs by vertex, of type `t`: how Dijkstra's search keeps the
--| least cost settled for each vertex and the least each has been queued
--| at. `get` is the cost the table has for a vertex, if any; `set` gives a
--| vertex a cost, replacing any it had. The three laws are all the search's
--| proof uses, so any table that keeps them will do: [`Graph.mapCosts`]
--| keeps the costs in a `Map`.
type Graph.Costs (v: Type) (t: Type) = {
  empty: t,
  get: t → v → Option Nat,
  set: t → v → Nat → t,
  --| The empty table has no cost for any vertex.
  getEmpty: ∀ (vertex: v) => get empty vertex = None,
  --| A vertex has the cost it was last set to.
  getSet: ∀ (table: t) (vertex: v) (cost: Nat) => get (set table vertex cost) vertex = Some cost,
  --| Setting one vertex's cost leaves every other vertex's as it was.
  getSetOther: ∀ (table: t) (vertex: v) (cost: Nat) (other: v) => other ≠ vertex
    → get (set table vertex cost) other = get table other
}

--| Costs kept in a `Map`: `get` is `Map.get` and `set` is `Map.insert`.
def Graph.mapCosts [auto ord: Ord v]: Graph.Costs v (Map v Nat) := {
  empty = Map.empty,
  get = table vertex => table.get vertex,
  set = table vertex cost => table.insert vertex cost,
  getEmpty = vertex => Map.getEmpty vertex,
  getSet = table vertex cost => Map.getInsert vertex cost table,
  getSetOther = table vertex cost other apart => Map.getInsertOther vertex cost other apart table
}

--| Whether the table has a cost for `vertex`.
def Graph.Costs.has (costs: Graph.Costs v t) (table: t) (vertex: v): Bool := match costs.get table vertex with
  | Some _ => True
  | None => False

--| A vertex with a cost is one the table has.
theorem Graph.Costs.hasOfGet ∀ (costs: Graph.Costs v t) [table: t] [vertex: v] [cost: Nat]
    (got: costs.get table vertex = Some cost):
    costs.has table vertex = True :=
  rewrite got

--| A vertex the table has has some cost.
theorem Graph.Costs.getOfHas ∀ (costs: Graph.Costs v t) [table: t] [vertex: v]
    (there: costs.has table vertex = True):
    ∃ (cost: Nat) => costs.get table vertex = Some cost :=
  match got: costs.get table vertex with | Some cost => Witness cost byComputing

--| A vertex just set is one the table has.
theorem Graph.Costs.hasSetSame ∀ (costs: Graph.Costs v t) (table: t) (vertex: v) (cost: Nat):
    costs.has (costs.set table vertex cost) vertex = True :=
  costs.hasOfGet (costs.getSet table vertex cost)

--| Setting a vertex's cost keeps every vertex the table had.
theorem Graph.Costs.hasSetKeeps ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (table: t) (vertex: v)
    (cost: Nat) [other: v]
    (there: costs.has table other = True):
    costs.has (costs.set table vertex cost) other = True :=
  match same: other == vertex with
    | True => rewrite same.read then costs.hasSetSame table vertex cost
    | False => rewrite costs.getSetOther table vertex cost other same.read then there

--| After setting a vertex's cost, a vertex has either that cost, being the
--| vertex set, or what it had before.
theorem Graph.Costs.getSetCases ∀ [auto ord: Ord v] (costs: Graph.Costs v t) [table: t] [vertex: v] [cost: Nat]
    [other: v] [found: Nat]
    (there: costs.get (costs.set table vertex cost) other = Some found):
    ((other = vertex) ∧ (found = cost)) ∨ (costs.get table other = Some found) :=
  match same: other == vertex with
    | True =>
      let equal := same.read
      Inl
        (Both equal (Option.someInjective (Eq.trans there.flipped (rewrite equal then costs.getSet table vertex cost))))
    | False => Inr (Eq.trans (Eq.flipped (costs.getSetOther table vertex cost other same.read)) there)

--| Setting the cost of a vertex the table doesn't have keeps every cost it
--| has.
theorem Graph.Costs.getSetKeeps ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (table: t) (vertex: v) (cost: Nat)
    (fresh: costs.has table vertex = False)
    [other: v] [found: Nat]
    (there: costs.get table other = Some found):
    costs.get (costs.set table vertex cost) other = Some found :=
  match same: other == vertex with
    | True =>
      let equal := same.read
      Void.impossible (Bool.falseNotTrue (Eq.trans fresh.flipped (rewrite <- equal then costs.hasOfGet there)))
    | False => Eq.trans (costs.getSetOther table vertex cost other same.read) there

-- Numbered vertices

--| Numbers some vertices from `0` to `size - 1`, each with its own number, so
--| that a search can keep their costs in an array: `graph.distances (index
--| := grid.index) sources`. `decode` gives a vertex's number back as the
--| vertex. Vertices without a number are allowed; their costs are kept in a
--| map. The two proofs are erased at run time, so an index is its size and
--| two functions.
type Graph.Index (v: Type) = {
  size: Nat,
  number: v → Option Nat,
  decode: Nat → Option v,
  --| Every number is below `size`.
  below: ∀ (vertex: v) (i: Nat) => number vertex = Some i → i < size,
  --| Decoding a vertex's number gives the vertex back.
  roundTrip: ∀ (vertex: v) (i: Nat) => number vertex = Some i → decode i = Some vertex
}

--| The index that numbers no vertex, and so has size 0: [`Graph.distances`]
--| without an index keeps its costs in maps.
def Graph.Index.none: Graph.Index v := {
  size = 0,
  number = _ => None,
  decode = _ => None,
  below = vertex i numbered => (Option.noneNotSome i numbered).impossible,
  roundTrip = vertex i numbered => (Option.noneNotSome i numbered).impossible
}

--| Two vertices with the same number are the same vertex.
theorem Graph.Index.sameNumber ∀ (index: Graph.Index v) [a b: v] [i: Nat]
    (numberA: index.number a = Some i)
    (numberB: index.number b = Some i):
    a = b :=
  Option.someInjective (Eq.trans (index.roundTrip a i numberA).flipped (index.roundTrip b i numberB))

--| Costs by vertex for [`Graph.indexCosts`]: a cell for each number below
--| the index's size, holding the cost of the vertex with that number if it
--| has one, and a map for the vertices without a number. The proofs are
--| erased at run time.
type Graph.IndexTable (v: Type) (index: Graph.Index v) [auto ord: Ord v] = {
  cells: Array (Option Nat),
  rest: Map v Nat,
  --| There is a cell for every number.
  sized: cells.size = index.size,
  --| A cell with a cost belongs to the vertex its number decodes to.
  numbered: ∀ (i cost: Nat) (vertex: v) => cells.getOr i None = Some cost
    → index.decode i = Some vertex
    → index.number vertex = Some i,
  --| The map has only vertices without a number.
  unnumbered: ∀ (vertex: v) => rest.contains vertex = True → index.number vertex = None
}

--| The table with no costs.
def Graph.IndexTable.empty [auto ord: Ord v] (index: Graph.Index v): Graph.IndexTable v index := {
  cells = Array.replicate index.size None,
  rest = Map.empty,
  sized = Array.sizeReplicate index.size None,
  numbered = i cost vertex there decoded =>
    Void.impossible (Option.noneNotSome cost (rewrite Array.getOrReplicate index.size None i at there then there)),
  unnumbered = vertex there => cases
}

--| The cost the table has for `vertex`: its cell's, or the map's for a vertex
--| without a number.
@[noReceiver]
def Graph.IndexTable.get [auto ord: Ord v] (index: Graph.Index v)
    (table: Graph.IndexTable v index) (vertex: v):
    Option Nat :=
  match index.number vertex with
    | Some i => table.cells.getOr i None
    | None => table.rest.get vertex

--| Setting a numbered vertex's cell keeps every cell with a cost belonging
--| to its vertex.
theorem Graph.IndexTable.setNumbered ∀ (index: Graph.Index v) (cells: Array (Option Nat))
    (kept: ∀ (i cost: Nat) (vertex: v) => cells.getOr i None = Some cost
      → index.decode i = Some vertex
      → index.number vertex = Some i)
    (vertex: v) (cost i: Nat)
    (numbered: index.number vertex = Some i)
    (j found: Nat) (other: v)
    (there: (cells.set i (Some cost)).getOr j None = Some found)
    (decoded: index.decode j = Some other):
    index.number other = Some j :=
  if same: j = i then
    let isVertex: other = vertex :=
      Option.someInjective (Eq.trans decoded.flipped (rewrite same then index.roundTrip vertex i numbered))
    rewrite isVertex, same then numbered
  else kept j found other (rewrite Array.getOrSetOther cells i (Some cost) j None same at there then there) decoded

--| Putting a vertex without a number in the map keeps the map to such
--| vertices.
theorem Graph.IndexTable.insertUnnumbered ∀ [auto ord: Ord v] (index: Graph.Index v) (rest: Map v Nat)
    (kept: ∀ (vertex ∈ rest) => index.number vertex = None)
    (vertex: v) (cost: Nat)
    (unnumbered: index.number vertex = None) (other: v)
    (there: other ∈ rest.insert vertex cost):
    index.number other = None :=
  match same: other == vertex with
    | True => rewrite same.read then unnumbered
    | False => kept other (rewrite Map.getInsertOther vertex cost other same.read rest at there then there)

--| The table with `vertex` given `cost`. The array is changed in place when
--| nothing else holds the table.
@[noReceiver]
def Graph.IndexTable.set [auto ord: Ord v] (index: Graph.Index v)
    (table: Graph.IndexTable v index)
    (vertex: v) (cost: Nat):
    Graph.IndexTable v index :=
  Graph.IndexTable.setAt index table vertex cost (index.number vertex) byComputing

--| `set`, given the vertex's number.
@[noReceiver]
def Graph.IndexTable.setAt [auto ord: Ord v] (index: Graph.Index v)
    (table: Graph.IndexTable v index)
    (vertex: v) (cost: Nat):
    (number: Option Nat) → index.number vertex = number → Graph.IndexTable v index
  | Some i, numbered =>
    -- Taken apart rather than projected, so that the array is moved out of
    -- the table and changed in place: projecting `cells` and then `rest`
    -- would leave the table holding the array while `set` runs.
    match table with
      | { cells, rest, sized, numbered = kept, unnumbered } => {
        cells = cells.set i (Some cost),
        rest,
        sized = rewrite Array.sizeSet cells i (Some cost) then sized,
        numbered = Graph.IndexTable.setNumbered index cells kept vertex cost i numbered,
        unnumbered
      }
  | None, numbered =>
    match table with
      | { cells, rest, sized, numbered = kept, unnumbered = restKept } => {
        cells,
        rest = rest.insert vertex cost,
        sized,
        numbered = kept,
        unnumbered = Graph.IndexTable.insertUnnumbered index rest restKept vertex cost numbered
      }

--| A vertex has the cost it was last set to.
theorem Graph.IndexTable.getSetAt ∀ [auto ord: Ord v] (index: Graph.Index v)
    (table: Graph.IndexTable v index)
    (vertex: v) (cost: Nat) (number: Option Nat)
    (numbered: index.number vertex = number):
    Graph.IndexTable.get index (Graph.IndexTable.setAt index table vertex cost number numbered) vertex = Some cost :=
  match number with
    | Some i =>
      rewrite numbered then
        Array.getOrSet table.cells i (Some cost) None (rewrite table.sized then index.below vertex i numbered)
    | None => rewrite numbered then Map.getInsert vertex cost table.rest

--| Setting one vertex's cost leaves every other vertex's as it was.
theorem Graph.IndexTable.getSetAtOther ∀ [auto ord: Ord v] (index: Graph.Index v)
    (table: Graph.IndexTable v index)
    (vertex: v) (cost: Nat) (other: v)
    (apart: other ≠ vertex) (number: Option Nat)
    (numbered: index.number vertex = number):
    Graph.IndexTable.get index (Graph.IndexTable.setAt index table vertex cost number numbered) other
      = Graph.IndexTable.get index table other :=
  match number with
    | Some i =>
      match otherNumbered: index.number other with
        | Some j => Array.getOrSetOther table.cells i (Some cost) j None (same =>
          apart (Graph.Index.sameNumber index otherNumbered (rewrite <- same at numbered then numbered)))
        | None => byComputing
    | None =>
      match otherNumbered: index.number other with
        | Some j => byComputing
        | None => Map.getInsertOther vertex cost other apart table.rest

--| Costs kept by number in an array, for the vertices `index` numbers, and in
--| a `Map` for the rest: what [`Graph.distances`] uses when given an index.
def Graph.indexCosts [auto ord: Ord v] (index: Graph.Index v): Graph.Costs v (Graph.IndexTable v index) := {
  empty = Graph.IndexTable.empty index,
  get = table vertex => Graph.IndexTable.get index table vertex,
  set = table vertex cost => Graph.IndexTable.set index table vertex cost,
  getEmpty = vertex =>
    match numbered: index.number vertex with
      | Some i => Array.getOrReplicate index.size None i
      | None => Map.getEmpty vertex,
  getSet = table vertex cost => Graph.IndexTable.getSetAt index table vertex cost (index.number vertex) byComputing,
  getSetOther = table vertex cost other apart =>
    Graph.IndexTable.getSetAtOther index table vertex cost other apart (index.number vertex) byComputing
}

--| Cell `j` of the cells after the one numbered `start` is numbered
--| `start + Succ j`.
theorem Graph.Index.shift ∀ (start j: Nat): start + 1 + j = start + Succ j := arithmetic

--| The vertex and cost of each cell with a cost, numbering the cells from
--| `start`, in order.
def Graph.Index.entries (index: Graph.Index v): (start: Nat) → (cells: List (Option Nat)) → List (v, Nat)
  | _, [] => []
  | start, [None, ..rest] => index.entries (start + 1) rest
  | start, [Some cost, ..rest] =>
    match index.decode start with
      | Some vertex => [(vertex, cost), ..index.entries (start + 1) rest]
      | None => index.entries (start + 1) rest

--| The entries have no pair for a vertex whose number isn't a cell's, when
--| each cell with a cost belongs to the vertex its number decodes to.
theorem Graph.Index.lookupEntriesOff ∀ [auto ord: Ord v] (index: Graph.Index v) (vertex: v)
    (start: Nat) (cells: List (Option Nat))
    (numbered: ∀ (j cost: Nat) (other: v) => cells.getOr j None = Some cost
      → index.decode (start + j) = Some other
      → index.number other = Some (start + j))
    (off: ∀ (j: Nat) => index.number vertex ≠ Some (start + j)):
    Map.lookupLast vertex (index.entries start cells) = None :=
  match cells with
    | [] => byComputing
    | [None, ..rest] =>
      index.lookupEntriesOff vertex
        (start + 1)
        rest
        (j cost other there decoded =>
          rewrite <- Graph.Index.shift start j then
            numbered (Succ j) cost other there (rewrite Graph.Index.shift start j at decoded then decoded))
        (j same => off (Succ j) (rewrite Graph.Index.shift start j at same then same))
    | [Some cost, ..rest] =>
      let tail :=
        index.lookupEntriesOff vertex
          (start + 1)
          rest
          (j found other there decoded =>
            rewrite <- Graph.Index.shift start j then
              numbered (Succ j) found other there (rewrite Graph.Index.shift start j at decoded then decoded))
          (j same => off (Succ j) (rewrite Graph.Index.shift start j at same then same))
      match decoded: index.decode start with
        | None => tail
        | Some other =>
          rewrite Map.lookupLastConsOther vertex other cost (index.entries (start + 1) rest) (same =>
                off 0
                  (rewrite same then numbered 0 cost other byComputing (rewrite Nat.addZero start then decoded))) then
            tail

--| The entries' pair for a vertex numbered `start + j` has the cost in cell
--| `j`, when each cell with a cost belongs to the vertex its number decodes
--| to.
theorem Graph.Index.lookupEntriesAt ∀ [auto ord: Ord v] (index: Graph.Index v) (vertex: v) (start: Nat)
    (cells: List (Option Nat)) (j: Nat)
    (numbered: ∀ (j cost: Nat) (other: v) => cells.getOr j None = Some cost
      → index.decode (start + j) = Some other
      → index.number other = Some (start + j))
    (at: index.number vertex = Some (start + j)):
    Map.lookupLast vertex (index.entries start cells) = cells.getOr j None :=
  match cells, j with
    | [], j => byComputing
    | [None, ..rest], Zero =>
      index.lookupEntriesOff vertex
        (start + 1)
        rest
        (j cost other there decoded =>
          rewrite <- Graph.Index.shift start j then
            numbered (Succ j) cost other there (rewrite Graph.Index.shift start j at decoded then decoded))
        (k same => arithmetic [Option.someInjective (Eq.trans at.flipped same)])
    | [Some cost, ..rest], Zero =>
      let atStart: index.number vertex = Some start := rewrite Nat.addZero start at at then at
      let tail :=
        index.lookupEntriesOff vertex
          (start + 1)
          rest
          (j found other there decoded =>
            rewrite <- Graph.Index.shift start j then
              numbered (Succ j) found other there (rewrite Graph.Index.shift start j at decoded then decoded))
          (k same => arithmetic [Option.someInjective (Eq.trans atStart.flipped same)])
      rewrite index.roundTrip vertex start atStart then
        Map.lookupLastConsSame vertex cost (index.entries (start + 1) rest) tail
    | [None, ..rest], Succ k =>
      index.lookupEntriesAt vertex
        (start + 1)
        rest
        k
        (j cost other there decoded =>
          rewrite <- Graph.Index.shift start j then
            numbered (Succ j) cost other there (rewrite Graph.Index.shift start j at decoded then decoded))
        (rewrite Graph.Index.shift start k then at)
    | [Some cost, ..rest], Succ k =>
      let tail :=
        index.lookupEntriesAt vertex
          (start + 1)
          rest
          k
          (j found other there decoded =>
            rewrite <- Graph.Index.shift start j then
              numbered (Succ j) found other there (rewrite Graph.Index.shift start j at decoded then decoded))
          (rewrite Graph.Index.shift start k then at)
      match decoded: index.decode start with
        | None => tail
        | Some other =>
          rewrite Map.lookupLastConsOther vertex other cost (index.entries (start + 1) rest) (same =>
                let otherAt := numbered 0 cost other byComputing (rewrite Nat.addZero start then decoded)
                arithmetic [Option.someInjective (Eq.trans at.flipped (rewrite <- same at otherAt then otherAt))]) then
            tail

--| The table as a map: the cells with a cost in order of their numbers,
--| with the vertices their numbers decode to, then the vertices without a
--| number. When the numbers follow the vertices' order, as a grid's do row by
--| row, the map is built in O(n).
@[noReceiver]
def Graph.IndexTable.toMap [auto ord: Ord v] (index: Graph.Index v) (table: Graph.IndexTable v index): Map v Nat :=
  (index.entries 0 table.cells.toList ++ table.rest.toList).toMap

--| The map has what the table has.
theorem Graph.IndexTable.getToMap ∀ [auto ord: Ord v] (index: Graph.Index v)
    (table: Graph.IndexTable v index) (vertex: v):
    (Graph.IndexTable.toMap index table).get vertex = Graph.IndexTable.get index table vertex :=
  let entries := index.entries 0 table.cells.toList
  let restGot := Map.lookupLastToList table.rest vertex
  let cellsNumbered: ∀ (j cost: Nat) (other: v) => table.cells.toList.getOr j None = Some cost
    → index.decode (0 + j) = Some other
    → index.number other = Some (0 + j) :=
    j cost other there decoded => table.numbered j cost other there decoded
  rewrite Map.getFromList vertex (entries ++ table.rest.toList) then
    match numberedAs: index.number vertex with
      | None =>
        match got: table.rest.get vertex with
          | Some cost => Map.lookupLastAppendRight vertex table.rest.toList (Eq.trans restGot got) entries
          | None =>
            Eq.trans
              (Map.lookupLastAppendLeft vertex table.rest.toList (Eq.trans restGot got) entries)
              (index.lookupEntriesOff vertex 0 table.cells.toList cellsNumbered (j same =>
                Option.noneNotSome (0 + j) (Eq.trans numberedAs.flipped same)))
      | Some i =>
        let restMissing: table.rest.get vertex = None := match got: table.rest.get vertex with
          | None => byComputing
          | Some cost =>
            Void.impossible
              (Option.noneNotSome i
                (Eq.trans
                  (Eq.flipped (table.unnumbered vertex (Map.containsOfGet table.rest vertex cost got)))
                  numberedAs))
        Eq.trans
          (Map.lookupLastAppendLeft vertex table.rest.toList (Eq.trans restGot restMissing) entries)
          (index.lookupEntriesAt vertex 0 table.cells.toList i cellsNumbered numberedAs)

-- Dijkstra's algorithm

--| `Graph.Bound` for costs read by `get`: `vertex` has a cost of no more
--| than `cost`.
def Graph.BoundBy (get: v → Option Nat) (cost: Nat) (vertex: v): Prop :=
  Exists Nat (found => (get vertex = Some found) ∧ (found ≤ cost))

--| A bound still holds for a larger cost.
theorem Graph.boundByWeaken ∀ (get: v → Option Nat) (cost more: Nat) (vertex: v)
    (bound: Graph.BoundBy get cost vertex)
    (le: cost ≤ more):
    Graph.BoundBy get more vertex :=
  Exists.elim bound (found both => Witness found (Both both.left (arithmetic [both.right, le])))

--| `Graph.SearchResult` for a result read by `get`, as the search over any
--| cost table proves it. At [`Graph.mapCosts`] it is `SearchResult` itself.
def Graph.SearchResultBy (graph: Graph v) (sources: List (v, Nat)) (reach: v → Nat → Prop) (get: v → Option Nat):
    Prop :=
  (∀ (vertex: v) (cost: Nat) => get vertex = Some cost → reach vertex cost)
    ∧ ((∀ (source: v) (start: Nat) => (source, start) ∈ sources → Graph.BoundBy get start source)
      ∧ (∀ (vertex: v) (cost: Nat) => get vertex = Some cost
        → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → Graph.BoundBy get (cost + weight) next))

--| The vertices of `universe` the table of settled costs doesn't have yet.
def Graph.unsettledAt (costs: Graph.Costs v t) (universe: List v) (settled: t): Nat :=
  universe.count (vertex => !costs.has settled vertex)

--| Settling more, including a vertex of `universe` not settled before,
--| leaves fewer unsettled.
theorem Graph.unsettledAtFewer ∀ (costs: Graph.Costs v t) (universe: List v) (settled more: t)
    (grows: ∀ (vertex: v) => costs.has settled vertex = True → costs.has more vertex = True) (vertex: v)
    (member: vertex ∈ universe)
    (fresh: costs.has settled vertex = False)
    (now: costs.has more vertex = True):
    Graph.unsettledAt costs universe more < Graph.unsettledAt costs universe settled :=
  List.countLtMem universe
    (other => !costs.has more other)
    (other => !costs.has settled other)
    (other inside kept =>
      match there: costs.has settled other with
        | True => rewrite grows other there at kept then kept
        | False => byComputing)
    vertex
    member
    (rewrite fresh)
    (rewrite now)

--| Whether `total` is less than the cost `best` has for `vertex`; it is
--| when `best` has none.
def Graph.improves (costs: Graph.Costs v t) (best: t) (vertex: v) (total: Nat): Bool := match costs.get best vertex with
  | None => True
  | Some known => total < known

--| A cost that doesn't improve is no less than one `best` has.
theorem Graph.improvesFalse ∀ (costs: Graph.Costs v t) (best: t) (vertex: v) (total: Nat)
    (no: Graph.improves costs best vertex total = False):
    Exists Nat (known => (costs.get best vertex = Some known) ∧ (known ≤ total)) :=
  match got: costs.get best vertex with | Some known => Witness known (Both byComputing arithmetic)

--| A cost that improves is less than any `best` has.
theorem Graph.improvesTrue ∀ (costs: Graph.Costs v t) (best: t) (vertex: v) (total: Nat)
    (yes: Graph.improves costs best vertex total = True) (known: Nat)
    (got: costs.get best vertex = Some known):
    total < known :=
  rewrite got at yes then arithmetic

--| Each edge leads to a vertex it gets to for less than `best` has, at `cost`
--| plus the edge's: the vertex queued at that cost, and the cost kept in
--| `best`. A settled vertex is never queued again: `best` has it for no more
--| than its settled cost, which no later cost is below.
@[tailrec]
def Graph.relaxEdges [auto ord: Ord v] (costs: Graph.Costs v t) (cost: Nat):
    (edges: List (v, Nat)) → (queue: Set (Nat, v)) → (best: t) → (Set (Nat, v), t)
  | [], queue, best => (queue, best)
  | [(next, weight), ..rest], queue, best =>
    if Graph.improves costs best next (cost + weight) then
      Graph.relaxEdges costs cost rest (queue.insert (cost + weight, next)) (costs.set best next (cost + weight))
    else Graph.relaxEdges costs cost rest queue best

--| Relaxing edges keeps what the queue had.
theorem Graph.relaxKeeps ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (cost: Nat) (edges: List (v, Nat))
    (queue: Set (Nat, v)) (best: t) (entry: (Nat, v))
    (there: entry ∈ queue):
    entry ∈ (Graph.relaxEdges costs cost edges queue best).fst :=
  match edges with
    | [] => there
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | True =>
          Graph.relaxKeeps costs cost rest
            (queue.insert (cost + weight, next))
            (costs.set best next (cost + weight))
            entry
            (Set.containsInsertMono queue (cost + weight, next) entry there)
        | False => Graph.relaxKeeps costs cost rest queue best entry there

--| Relaxing edges queues nothing but each edge's vertex at `cost` plus its
--| cost.
theorem Graph.relaxAdded ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (cost: Nat) (edges: List (v, Nat))
    (queue: Set (Nat, v)) (best: t) (total: Nat) (vertex: v)
    (there: ((total, vertex)) ∈ (Graph.relaxEdges costs cost edges queue best).fst):
    (((total, vertex)) ∈ queue) ∨ (Exists Nat (weight => ((vertex, weight) ∈ edges) ∧ (total = cost + weight))) :=
  match edges with
    | [] => Inl there
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | False =>
          match Graph.relaxAdded costs cost rest queue best total vertex there with
            | Inl old => Inl old
            | Inr (Witness found (Both member costsEqual)) => Inr (Witness found (Both (Inr member) costsEqual))
        | True =>
          match Graph.relaxAdded costs cost rest
            (queue.insert (cost + weight, next))
            (costs.set best next (cost + weight))
            total
            vertex
            there with
            | Inr (Witness found (Both member costsEqual)) => Inr (Witness found (Both (Inr member) costsEqual))
            | Inl inserted =>
              match same: (total, vertex) == (cost + weight, next) with
                | True =>
                  let equal := DecEq.sound [x := (total, vertex)] [y := (cost + weight, next)] same
                  Inr
                    (Witness weight
                      (Both
                        (Inl (Eq.cong (found => (found, weight)) (Eq.cong Pair.snd equal).flipped))
                        (Eq.cong Pair.fst equal)))
                | False =>
                  Inl
                    (Eq.trans
                      (Eq.flipped
                        (Set.containsInsertOther queue
                          (cost + weight, next)
                          (total, vertex)
                          (DecEq.soundFalse _ _ same)))
                      inserted)

--| Each cost relaxing edges records in `best` was there before, or is
--| queued.
theorem Graph.relaxBest ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (cost: Nat) (edges: List (v, Nat))
    (queue: Set (Nat, v)) (best: t) (vertex: v) (found: Nat)
    (got: costs.get (Graph.relaxEdges costs cost edges queue best).snd vertex = Some found):
    (costs.get best vertex = Some found) ∨ (((found, vertex)) ∈ (Graph.relaxEdges costs cost edges queue best).fst) :=
  match edges with
    | [] => Inl got
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | False => Graph.relaxBest costs cost rest queue best vertex found got
        | True =>
          let more := queue.insert (cost + weight, next)
          match Graph.relaxBest costs cost rest more (costs.set best next (cost + weight)) vertex found got with
            | Inr queued => Inr queued
            | Inl inserted =>
              match costs.getSetCases inserted with
                | Inr old => Inl old
                | Inl (Both same costsEqual) =>
                  Inr
                    (rewrite same, costsEqual then
                      Graph.relaxKeeps costs cost rest more
                        (costs.set best next (cost + weight))
                        (cost + weight, next)
                        (Set.containsInsert (cost + weight, next) queue))

--| Relaxing edges never raises a cost `best` has.
theorem Graph.relaxLowers ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (cost: Nat) (edges: List (v, Nat))
    (queue: Set (Nat, v)) (best: t) (vertex: v) (known: Nat)
    (got: costs.get best vertex = Some known):
    Exists Nat (found =>
      (costs.get (Graph.relaxEdges costs cost edges queue best).snd vertex = Some found) ∧ (found ≤ known)) :=
  match edges with
    | [] => Witness known (Both got (Nat.leRefl known))
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | False => Graph.relaxLowers costs cost rest queue best vertex known got
        | True =>
          let more := queue.insert (cost + weight, next)
          let lowered := costs.set best next (cost + weight)
          match same: vertex == next with
            | True =>
              let equal := same.read
              let less := Graph.improvesTrue costs best next (cost + weight) better known (rewrite <- equal then got)
              let (Witness found (Both final le)) :=
                Graph.relaxLowers costs cost rest more lowered vertex
                  (cost + weight)
                  (rewrite equal then costs.getSet best next (cost + weight))
              Witness found (Both final (arithmetic [le, less]))
            | False =>
              Graph.relaxLowers costs cost rest more lowered vertex known
                (Eq.trans (costs.getSetOther best next (cost + weight) vertex same.read) got)

--| After relaxing edges, `best` has each edge's vertex for no more than
--| `cost` plus the edge's.
theorem Graph.relaxCovers ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (cost: Nat) (edges: List (v, Nat))
    (queue: Set (Nat, v)) (best: t) (next: v) (weight: Nat)
    (member: (next, weight) ∈ edges):
    Exists Nat (found =>
      (costs.get (Graph.relaxEdges costs cost edges queue best).snd next = Some found) ∧ (found ≤ cost + weight)) :=
  match edges, member with
    | [], member => member.impossible
    | [(first, firstWeight), ..rest], Inr later =>
      match better: Graph.improves costs best first (cost + firstWeight) with
        | False => Graph.relaxCovers costs cost rest queue best next weight later
        | True =>
          Graph.relaxCovers costs cost rest
            (queue.insert (cost + firstWeight, first))
            (costs.set best first (cost + firstWeight))
            next
            weight
            later
    | [(first, firstWeight), ..rest], Inl here =>
      rewrite <- Eq.cong Pair.fst here, <- Eq.cong Pair.snd here then
        match better: Graph.improves costs best first (cost + firstWeight) with
          | False =>
            let (Witness known (Both got le)) := Graph.improvesFalse costs best first (cost + firstWeight) better
            let (Witness found (Both final lower)) := Graph.relaxLowers costs cost rest queue best first known got
            Witness found (Both final (arithmetic [le, lower]))
          | True =>
            let (Witness found (Both final lower)) :=
              Graph.relaxLowers costs cost rest
                (queue.insert (cost + firstWeight, first))
                (costs.set best first (cost + firstWeight))
                first
                (cost + firstWeight)
                (costs.getSet best first (cost + firstWeight))
            Witness found (Both final lower)

--| `Less` then anything is never a first comparison of `Greater`.
theorem Graph.notGreaterOfThen ∀ (first second: Ordering)
    (less: Ordering.andThen first second = Less):
    first ≠ Greater :=
  match first with
    | Less => same => Ordering.lessNotGreater same
    | Equal => same => Ordering.equalNotGreater same

--| The least pair of a queue costs no more than any pair in it.
theorem Graph.minLeast ∀ [auto ord: Ord v] (queue: Set (Nat, v)) (cost: Nat) (vertex: v)
    (found: queue.min = Some (cost, vertex))
    (other: Nat) (otherVertex: v)
    (there: ((other, otherVertex)) ∈ queue):
    cost ≤ other :=
  match entries: Map.toList queue.items with
    | [] =>
      Void.impossible
        (Option.someNotNone (cost, vertex) (Eq.trans found.flipped (rewrite Map.minToList queue.items, entries)))
    | [(key, unit), ..rest] =>
      let first: queue.min = Some key := rewrite Map.minToList queue.items, entries
      let same: key = (cost, vertex) := Option.someInjective (Eq.trans first.flipped found)
      let member := Map.memKeysOfContains queue.items (other, otherVertex) there
      rewrite entries at member then
        match member with
          | Inl here => rewrite Eq.cong Pair.fst (Eq.trans same.flipped here) then Nat.leRefl other
          | Inr later =>
            let sorted := Map.toListSorted queue.items
            rewrite entries at sorted then
              let (Both bottom ascending) := sorted
              let above := Map.Spec.keysAbove _ (other, otherVertex) (Some key) rest ascending later
              rewrite same at above then Nat.leOfCompare cost other (Graph.notGreaterOfThen _ _ above)

--| What the search may settle: the sources' vertices and the listed ones.
def Graph.universe (graph: Graph v) (sources: List (v, Nat)): List v := sources.map Pair.fst ++ graph.vertices

--| Every vertex queued at the start is in the universe.
theorem Graph.startQueued ∀ [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (cost: Nat) (vertex: v)
    (there: ((cost, vertex)) ∈ (Graph.relaxEdges costs 0 sources Set.empty costs.empty).fst):
    vertex ∈ graph.universe sources :=
  match Graph.relaxAdded costs 0 sources Set.empty costs.empty cost vertex there with
    | Inl none => cases
    | Inr (Witness start (Both member costsEqual)) =>
      List.memAppendLeft vertex
        (sources.map Pair.fst)
        graph.vertices
        (List.memMap sources (vertex, start) member Pair.fst)

--| Every vertex queued after popping the least pair is in the universe.
theorem Graph.restQueued ∀ [auto ord: Ord v] (graph: Graph v) (sources: List (v, Nat)) (queue: Set (Nat, v))
    (popped: (Nat, v)) (rest: Set (Nat, v))
    (found: queue.popMin = Some (popped, rest))
    (queued: ∀ (cost: Nat) (vertex: v) => ((cost, vertex)) ∈ queue → vertex ∈ graph.universe sources)
    (cost: Nat) (vertex: v)
    (there: ((cost, vertex)) ∈ rest):
    vertex ∈ graph.universe sources :=
  let (Both least restIs) := Set.popMinSome queue popped rest found
  queued cost vertex (Set.containsOfRemove queue popped (cost, vertex) (rewrite restIs at there then there))

--| Every vertex queued after relaxing a vertex's edges is in the universe.
theorem Graph.relaxedQueued ∀ [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (from: v) (fromCost: Nat) (rest: Set (Nat, v)) (best: t)
    (queued: ∀ (cost: Nat) (vertex: v) => ((cost, vertex)) ∈ rest → vertex ∈ graph.universe sources)
    (cost: Nat) (vertex: v)
    (there: ((cost, vertex)) ∈ (Graph.relaxEdges costs fromCost (graph.edges from) rest best).fst):
    vertex ∈ graph.universe sources :=
  match Graph.relaxAdded costs fromCost (graph.edges from) rest best cost vertex there with
    | Inl inRest => queued cost vertex inRest
    | Inr (Witness weight (Both edge costsEqual)) =>
      List.memAppendRight vertex (sources.map Pair.fst) graph.vertices (graph.listed from vertex weight edge)

--| What the search knows about the queue it popped `popped` from, once it
--| no longer holds that queue: some queue pops as `popped`, and every vertex
--| on it is in the universe. Being a proposition, it costs nothing at run
--| time, so the search holds only the popped pair and the rest.
def Graph.Queued [auto ord: Ord v] (graph: Graph v) (sources: List (v, Nat)) (popped: Option ((Nat, v), Set (Nat, v))):
    Prop :=
  ∃ (queue: Set (Nat, v)) => (queue.popMin = popped)
    ∧ (∀ (cost: Nat) (vertex: v) => ((cost, vertex)) ∈ queue → vertex ∈ graph.universe sources)

--| Popping a queue whose vertices are all in the universe.
theorem Graph.queuedPop ∀ [auto ord: Ord v] (graph: Graph v) (sources: List (v, Nat)) (queue: Set (Nat, v))
    (queued: ∀ (cost: Nat) (vertex: v) => ((cost, vertex)) ∈ queue → vertex ∈ graph.universe sources):
    Graph.Queued graph sources queue.popMin :=
  Witness queue (Both byComputing queued)

--| Every vertex left on the queue after popping is in the universe.
theorem Graph.queuedRest ∀ [auto ord: Ord v] (graph: Graph v) (sources: List (v, Nat))
    (popped: (Nat, v)) (rest: Set (Nat, v))
    (queued: Graph.Queued graph sources (Some (popped, rest)))
    (cost: Nat) (vertex: v)
    (there: ((cost, vertex)) ∈ rest):
    vertex ∈ graph.universe sources :=
  Exists.elim queued (queue facts =>
    Graph.restQueued graph sources queue popped rest facts.left facts.right cost vertex there)

--| The popped vertex is in the universe.
theorem Graph.queuedLeast ∀ [auto ord: Ord v] (graph: Graph v) (sources: List (v, Nat)) (cost: Nat)
    (vertex: v) (rest: Set (Nat, v))
    (queued: Graph.Queued graph sources (Some ((cost, vertex), rest))):
    vertex ∈ graph.universe sources :=
  Exists.elim queued (queue facts =>
    And.right facts cost vertex
      (Set.containsMin queue (cost, vertex) (And.left (Set.popMinSome queue (cost, vertex) rest facts.left))))

--| How many pairs the queue popped as `popped` held.
def Graph.poppedSize [auto ord: Ord v] (popped: Option ((Nat, v), Set (Nat, v))): Nat := match popped with
  | None => 0
  | Some (_, rest) => rest.size + 1

--| Popping a queue tells of no more pairs than it holds.
theorem Graph.poppedSizeAtMost ∀ [auto ord: Ord v] (queue: Set (Nat, v)): Graph.poppedSize queue.popMin ≤ queue.size :=
  match found: queue.popMin with
    | None => byComputing
    | Some (least, rest) => Set.sizePopMin queue least rest found

--| Dijkstra's algorithm, with its costs in tables of `costs`: `popped` is
--| the least (cost, vertex) pair still to look at with the rest of the
--| queue, or nothing when the queue is empty; `settled` the least cost
--| found for each vertex settled so far; `best` the least cost each vertex
--| has been queued at. The popped pair settles its vertex, unless it already
--| is, and queues the vertices its edges get to for less than `best` has. A
--| pair left behind by a cheaper one for its vertex is dropped when popped,
--| its vertex settled by then. The queue it was popped from is not an
--| argument, only `queued`, a proof about it: an argument would keep that
--| queue alive while `rest` is popped and pushed to, so none of its cells
--| could be updated in place.
@[tailrec]
def Graph.searchFrom [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (settled best: t) (popped: Option ((Nat, v), Set (Nat, v)))
    (queued: Graph.Queued graph sources popped):
    t
    decreasing (Graph.unsettledAt costs (graph.universe sources) settled, Graph.poppedSize popped)
:=
  match popped with
    | None => settled
    | Some ((cost, vertex), rest) =>
      let restQueued := Graph.queuedRest graph sources (cost, vertex) rest queued
      if fresh: costs.has settled vertex = False then
        let relaxed := Graph.relaxEdges costs cost (graph.edges vertex) rest best
        Graph.searchFrom graph costs sources
          (costs.set settled vertex cost)
          relaxed.snd
          relaxed.fst.popMin
          (Graph.queuedPop graph sources relaxed.fst
            (Graph.relaxedQueued graph costs sources vertex cost rest best restQueued))
          [decreasing := Nat.LexLess.First
            (Graph.unsettledAtFewer costs
              (graph.universe sources)
              settled
              (costs.set settled vertex cost)
              (other there => costs.hasSetKeeps settled vertex cost there)
              vertex
              (Graph.queuedLeast graph sources cost vertex rest queued)
              fresh
              (costs.hasSetSame settled vertex cost))]
      else
        Graph.searchFrom graph costs sources settled best rest.popMin
          (Graph.queuedPop graph sources rest restQueued)
          [decreasing := Nat.LexLess.Second byComputing (arithmetic [Graph.poppedSizeAtMost rest])]

--| Dijkstra's search with its costs in tables of `costs`: the table of
--| least costs it settles, from the sources, each given with the cost of
--| starting there. `Graph.distances` is this at [`Graph.mapCosts`].
def Graph.distancesWith [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat)): t :=
  let start := Graph.relaxEdges costs 0 sources Set.empty costs.empty
  graph.searchFrom costs sources costs.empty start.snd start.fst.popMin
    (Graph.queuedPop graph sources start.fst (Graph.startQueued graph costs sources))

--| The least cost to each vertex reachable from one of the sources, each
--| given with the cost of starting there. With an `index` that numbers the
--| vertices densely, such as a grid's positions row by row, the search keeps
--| the numbered vertices' costs in arrays rather than maps, which is faster;
--| [`Graph.distancesCorrect`] and [`Graph.distancesShortest`] hold for any
--| index, so the costs are the same. Without one (an index of size 0) every
--| cost is kept in a map.
def Graph.distances [auto ord: Ord v] (graph: Graph v)
    (index: Graph.Index v := Graph.Index.none) (sources: List (v, Nat)):
    Map v Nat :=
  -- Kept small enough for the optimiser to inline at each call, so that
  -- the map branch's `Ord` is the caller's own instance and the tree's
  -- lookups are specialised to it, as they were before there was an index
  -- (6% of day 15's instructions otherwise). So the indexed branch is a
  -- call, of a definition too large to inline.
  match index.size with
    | Zero => graph.distancesWith Graph.mapCosts sources
    | Succ _ => graph.distancesByIndex index sources

--| `Graph.distances` with the costs of the vertices `index` numbers in arrays:
--| the search's table, as [`Graph.IndexTable.toMap`] reads it.
def Graph.distancesByIndex [auto ord: Ord v] (graph: Graph v) (index: Graph.Index v) (sources: List (v, Nat)):
    Map v Nat :=
  let table := graph.distancesWith (Graph.indexCosts index) sources
  (index.entries 0 table.cells.toList ++ table.rest.toList).toMap

--| A cost the search still has to account for: the vertex is queued for no
--| more, or settled for no more.
def Graph.Pending [auto ord: Ord v] (costs: Graph.Costs v t) (queue: Set (Nat, v)) (settled: t) (cost: Nat) (vertex: v):
    Prop :=
  (Exists Nat (found => (found ≤ cost) ∧ (((found, vertex)) ∈ queue))) ∨ (Graph.BoundBy (costs.get settled) cost vertex)

--| A pending cost is pending for any larger one.
theorem Graph.pendingWeaken ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (queue: Set (Nat, v)) (settled: t)
    (cost more: Nat) (vertex: v)
    (pending: Graph.Pending costs queue settled cost vertex)
    (le: cost ≤ more):
    Graph.Pending costs queue settled more vertex :=
  match pending with
    | Inl (Witness found (Both below there)) => Inl (Witness found (Both (arithmetic [below, le]) there))
    | Inr bound => Inr (Graph.boundByWeaken (costs.get settled) cost more vertex bound le)

--| What holds at each step of the search.
--| Every queued pair and settled vertex is reached for its cost; each
--| source, each edge out of a settled vertex, and each cost in `best` is
--| pending; and nothing settled costs more than anything queued.
def Graph.SearchState [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (reach: v → Nat → Prop) (queue: Set (Nat, v)) (settled best: t):
    Prop :=
  (∀ (cost: Nat) (vertex: v) => ((cost, vertex)) ∈ queue → reach vertex cost)
    ∧ ((∀ (vertex: v) (cost: Nat) => costs.get settled vertex = Some cost → reach vertex cost)
      ∧ ((∀ (source: v) (start: Nat) => (source, start) ∈ sources → Graph.Pending costs queue settled start source)
        ∧ ((∀ (vertex: v) (cost: Nat) => costs.get settled vertex = Some cost
          → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex
            → Graph.Pending costs queue settled (cost + weight) next)
          ∧ ((∀ (vertex: v) (cost: Nat) => costs.get settled vertex = Some cost
            → ∀ (other: Nat) (otherVertex: v) => ((other, otherVertex)) ∈ queue → cost ≤ other)
            ∧ (∀ (vertex: v) (cost: Nat) => costs.get best vertex = Some cost
              → Graph.Pending costs queue settled cost vertex)))))

--| A pending cost stays pending when the queue keeps all but the popped
--| pair, the settled vertices stay, and the popped vertex is settled for no
--| more than the popped cost.
theorem Graph.pendingKept ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (queue newQueue: Set (Nat, v))
    (settled newSettled: t) (poppedCost: Nat) (poppedVertex: v) (poppedFound: Nat)
    (kept: ∀ (entry ∈ queue) => entry ≠ (poppedCost, poppedVertex) → entry ∈ newQueue)
    (stays: ∀ (vertex: v) (found: Nat) => costs.get settled vertex = Some found
      → costs.get newSettled vertex = Some found)
    (popped: costs.get newSettled poppedVertex = Some poppedFound)
    (cheaper: poppedFound ≤ poppedCost)
    (cost: Nat) (vertex: v)
    (pending: Graph.Pending costs queue settled cost vertex):
    Graph.Pending costs newQueue newSettled cost vertex :=
  match pending with
    | Inr (Witness found (Both got le)) => Inr (Witness found (Both (stays vertex found got) le))
    | Inl (Witness found (Both below there)) =>
      match same: (found, vertex) == (poppedCost, poppedVertex) with
        | True =>
          let equal := DecEq.sound [x := (found, vertex)] [y := (poppedCost, poppedVertex)] same
          let costsEqual: found = poppedCost := Eq.cong Pair.fst equal
          Inr
            (Witness poppedFound
              (Both (rewrite Eq.cong Pair.snd equal then popped) (arithmetic [costsEqual, cheaper, below])))
        | False => Inl (Witness found (Both below (kept (found, vertex) there (DecEq.soundFalse _ _ same))))

--| With nothing queued, a pending cost is a bound.
theorem Graph.boundOfPending ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (queue: Set (Nat, v)) (settled: t)
    (empty: queue.popMin = None)
    (cost: Nat) (vertex: v)
    (pending: Graph.Pending costs queue settled cost vertex):
    Graph.BoundBy (costs.get settled) cost vertex :=
  match pending with
    | Inr bound => bound
    | Inl (Witness found (Both below there)) =>
      Void.impossible
        (Bool.falseNotTrue
          (Eq.trans (Eq.flipped (Set.missingOfMinNone queue (Set.popMinNone queue empty) (found, vertex))) there))

--| Dropping a popped pair whose vertex is settled keeps the search state.
theorem Graph.skipKeeps ∀ [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (reach: v → Nat → Prop) (queue: Set (Nat, v)) (settled best: t) (cost: Nat) (vertex: v)
    (found: queue.min = Some (cost, vertex))
    (taken: costs.has settled vertex = True)
    (invariant: Graph.SearchState graph costs sources reach queue settled best):
    Graph.SearchState graph costs sources reach (queue.remove (cost, vertex)) settled best :=
  let (Both queuedReach (Both settledReached (Both sourcesPending (Both edgesPending (Both ordered bestPending))))) :=
    invariant
  let inQueue := Set.containsMin queue (cost, vertex) found
  Exists.elim (costs.getOfHas taken) (settledCost got =>
    let cheaper := ordered vertex settledCost got cost vertex inQueue
    let keep :=
      Graph.pendingKept costs queue
        (queue.remove (cost, vertex))
        settled
        settled
        cost
        vertex
        settledCost
        (entry there apart => Eq.trans (Set.containsRemoveOther queue (cost, vertex) entry apart) there)
        (other value got => got)
        got
        cheaper
    Both
      (other otherVertex there =>
        queuedReach other otherVertex (Set.containsOfRemove queue (cost, vertex) (other, otherVertex) there))
      (Both settledReached
        (Both
          (source start member => keep start source (sourcesPending source start member))
          (Both
            (from fromCost got next weight edge =>
              keep (fromCost + weight) next (edgesPending from fromCost got next weight edge))
            (Both
              (from fromCost got other otherVertex there =>
                ordered from fromCost got other otherVertex
                  (Set.containsOfRemove queue (cost, vertex) (other, otherVertex) there))
              (other otherCost got => keep otherCost other (bestPending other otherCost got)))))))

--| Settling the popped vertex and relaxing its edges keeps the search
--| state.
theorem Graph.settleKeeps ∀ [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (reach: v → Nat → Prop)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight))
    (queue: Set (Nat, v)) (settled best: t) (cost: Nat) (vertex: v)
    (found: queue.min = Some (cost, vertex))
    (fresh: costs.has settled vertex = False)
    (invariant: Graph.SearchState graph costs sources reach queue settled best):
    Graph.SearchState graph costs sources reach
      (Graph.relaxEdges costs cost (graph.edges vertex) (queue.remove (cost, vertex)) best).fst
      (costs.set settled vertex cost)
      (Graph.relaxEdges costs cost (graph.edges vertex) (queue.remove (cost, vertex)) best).snd :=
  let (Both queuedReach (Both settledReached (Both sourcesPending (Both edgesPending (Both ordered bestPending))))) :=
    invariant
  let rest := queue.remove (cost, vertex)
  let relaxed := Graph.relaxEdges costs cost (graph.edges vertex) rest best
  let inQueue := Set.containsMin queue (cost, vertex) found
  let reached := queuedReach cost vertex inQueue
  let poppedGot: costs.get (costs.set settled vertex cost) vertex = Some cost := costs.getSet settled vertex cost
  let keep :=
    Graph.pendingKept costs queue relaxed.fst settled
      (costs.set settled vertex cost)
      cost
      vertex
      cost
      (entry there apart =>
        Graph.relaxKeeps costs cost
          (graph.edges vertex)
          rest
          best
          entry
          (Eq.trans (Set.containsRemoveOther queue (cost, vertex) entry apart) there))
      (other value got => costs.getSetKeeps settled vertex cost fresh got)
      poppedGot
      (Nat.leRefl cost)
  let atLeast: ∀ (other: Nat) (otherVertex: v) => ((other, otherVertex)) ∈ relaxed.fst → cost ≤ other :=
    other otherVertex there =>
      match Graph.relaxAdded costs cost (graph.edges vertex) rest best other otherVertex there with
        | Inl inRest =>
          Graph.minLeast queue cost vertex found other otherVertex
            (Set.containsOfRemove queue (cost, vertex) (other, otherVertex) inRest)
        | Inr (Witness weight (Both edge costsEqual)) => rewrite costsEqual then arithmetic
  let newBest: ∀ (other: v) (otherCost: Nat) => costs.get relaxed.snd other = Some otherCost
    → Graph.Pending costs relaxed.fst (costs.set settled vertex cost) otherCost other :=
    other otherCost got =>
      match Graph.relaxBest costs cost (graph.edges vertex) rest best other otherCost got with
        | Inl old => keep otherCost other (bestPending other otherCost old)
        | Inr queued => Inl (Witness otherCost (Both (Nat.leRefl otherCost) queued))
  Both
    (other otherVertex there =>
      match Graph.relaxAdded costs cost (graph.edges vertex) rest best other otherVertex there with
        | Inl inRest =>
          queuedReach other otherVertex (Set.containsOfRemove queue (cost, vertex) (other, otherVertex) inRest)
        | Inr (Witness weight (Both edge costsEqual)) =>
          rewrite costsEqual then edgesReach vertex cost reached otherVertex weight edge)
    (Both
      (other otherCost got =>
        match costs.getSetCases got with
          | Inl (Both same costsEqual) => rewrite same, costsEqual then reached
          | Inr old => settledReached other otherCost old)
      (Both
        (source start member => keep start source (sourcesPending source start member))
        (Both
          (from fromCost got next weight edge =>
            match costs.getSetCases got with
              | Inl (Both same costsEqual) =>
                let (Witness bestCost (Both bestGot le)) :=
                  Graph.relaxCovers costs cost (graph.edges vertex) rest best next weight (rewrite <- same then edge)
                rewrite costsEqual then
                  Graph.pendingWeaken costs relaxed.fst
                    (costs.set settled vertex cost)
                    bestCost
                    (cost + weight)
                    next
                    (newBest next bestCost bestGot)
                    le
              | Inr old => keep (fromCost + weight) next (edgesPending from fromCost old next weight edge))
          (Both
            (from fromCost got other otherVertex there =>
              match costs.getSetCases got with
                | Inl (Both same costsEqual) => rewrite costsEqual then atLeast other otherVertex there
                | Inr old =>
                  arithmetic [ordered from fromCost old cost vertex inQueue, atLeast other otherVertex there])
            newBest))))

--| The search returns what `SearchResultBy` says, from any search state.
theorem Graph.searchFromCorrect ∀ [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (reach: v → Nat → Prop)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight))
    (queue: Set (Nat, v)) (settled best: t) (popped: Option ((Nat, v), Set (Nat, v)))
    (queued: Graph.Queued graph sources popped)
    (found: queue.popMin = popped)
    (invariant: Graph.SearchState graph costs sources reach queue settled best):
    Graph.SearchResultBy graph sources reach (costs.get (graph.searchFrom costs sources settled best popped queued))
    decreasing (Graph.unsettledAt costs (graph.universe sources) settled, queue.size)
:=
  match popped with
    | None =>
      rewrite Graph.searchFrom.eq1 graph costs sources settled best queued then
        let (Both queuedReach (Both settledReached (Both sourcesPending (Both edgesPending others)))) := invariant
        Both settledReached
          (Both
            (source start member =>
              Graph.boundOfPending costs queue settled found start source (sourcesPending source start member))
            (from fromCost got next weight edge =>
              Graph.boundOfPending costs queue settled found
                (fromCost + weight)
                next
                (edgesPending from fromCost got next weight edge)))
    | Some ((cost, vertex), rest) =>
      let (Both least restIs) := Set.popMinSome queue (cost, vertex) rest found
      let restQueued := Graph.queuedRest graph sources (cost, vertex) rest queued
      match taken: costs.has settled vertex with
        | True =>
          rewrite Graph.searchFrom.eq2.ifFalse graph costs sources settled best cost vertex rest queued taken then
            Graph.searchFromCorrect graph costs sources reach edgesReach rest settled best rest.popMin
              (Graph.queuedPop graph sources rest restQueued)
              byComputing
              (rewrite restIs then
                Graph.skipKeeps graph costs sources reach queue settled best cost vertex least taken invariant)
              [decreasing := Nat.LexLess.Second byComputing (Set.sizePopMin queue (cost, vertex) rest found)]
        | False =>
          let relaxed := Graph.relaxEdges costs cost (graph.edges vertex) rest best
          rewrite Graph.searchFrom.eq2.ifTrue graph costs sources settled best cost vertex rest queued taken then
            Graph.searchFromCorrect graph costs sources reach edgesReach relaxed.fst
              (costs.set settled vertex cost)
              relaxed.snd
              relaxed.fst.popMin
              (Graph.queuedPop graph sources relaxed.fst
                (Graph.relaxedQueued graph costs sources vertex cost rest best restQueued))
              byComputing
              (rewrite restIs then
                Graph.settleKeeps graph costs sources reach edgesReach queue settled best cost vertex least taken
                    invariant)
              [decreasing := Nat.LexLess.First
                (Graph.unsettledAtFewer costs
                  (graph.universe sources)
                  settled
                  (costs.set settled vertex cost)
                  (other there => costs.hasSetKeeps settled vertex cost there)
                  vertex
                  (Graph.queuedLeast graph sources cost vertex rest queued)
                  taken
                  (costs.hasSetSame settled vertex cost))]

--| Dijkstra's search over any cost table returns what `SearchResultBy`
--| says of the table it ends with, for any `reach` that holds at each
--| source for its starting cost and along each edge.
theorem Graph.distancesWithCorrect ∀ [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t)
    (sources: List (v, Nat)) (reach: v → Nat → Prop)
    (sourcesReach: ∀ (source: v) (start: Nat) => (source, start) ∈ sources → reach source start)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight)):
    Graph.SearchResultBy graph sources reach (costs.get (graph.distancesWith costs sources)) :=
  let start := Graph.relaxEdges costs 0 sources Set.empty costs.empty
  let nothing: ∀ (vertex: v) (cost: Nat) => costs.get costs.empty vertex = Some cost → Void := vertex cost got =>
    Option.noneNotSome cost (Eq.trans (costs.getEmpty vertex).flipped got)
  let startBest: ∀ (vertex: v) (cost: Nat) => costs.get start.snd vertex = Some cost
    → Graph.Pending costs start.fst costs.empty cost vertex :=
    vertex cost got =>
      match Graph.relaxBest costs 0 sources Set.empty costs.empty vertex cost got with
        | Inl none => (nothing vertex cost none).impossible
        | Inr queued => Inl (Witness cost (Both (Nat.leRefl cost) queued))
  let initial: Graph.SearchState graph costs sources reach start.fst costs.empty start.snd :=
    Both
      (cost vertex there =>
        match Graph.relaxAdded costs 0 sources Set.empty costs.empty cost vertex there with
          | Inl none => cases
          | Inr (Witness begin (Both member costsEqual)) =>
            let same: cost = begin := arithmetic
            rewrite same then sourcesReach vertex begin member)
      (Both
        (vertex cost got => (nothing vertex cost got).impossible)
        (Both
          (source begin member =>
            let (Witness found (Both got le)) :=
              Graph.relaxCovers costs 0 sources Set.empty costs.empty source begin member
            Graph.pendingWeaken costs start.fst costs.empty found begin source
              (startBest source found got)
              (arithmetic [le]))
          (Both
            (vertex cost got => (nothing vertex cost got).impossible)
            (Both (vertex cost got => (nothing vertex cost got).impossible) startBest))))
  Graph.searchFromCorrect graph costs sources reach edgesReach start.fst costs.empty start.snd start.fst.popMin
    (Graph.queuedPop graph sources start.fst (Graph.startQueued graph costs sources))
    byComputing
    initial

--| `SearchResultBy` for one lookup holds for any lookup that agrees with
--| it.
theorem Graph.searchResultBySame ∀ (graph: Graph v) (sources: List (v, Nat))
    (reach: v → Nat → Prop) (get other: v → Option Nat)
    (same: ∀ (vertex: v) => other vertex = get vertex)
    (result: Graph.SearchResultBy graph sources reach get):
    Graph.SearchResultBy graph sources reach other :=
  let (Both reached (Both sourcesBound closed)) := result
  let bound: ∀ (cost: Nat) (vertex: v) => Graph.BoundBy get cost vertex → Graph.BoundBy other cost vertex :=
    cost vertex (Witness found (Both got le)) => Witness found (Both (Eq.trans (same vertex) got) le)
  Both
    (vertex cost got => reached vertex cost (Eq.trans (same vertex).flipped got))
    (Both
      (source start member => bound start source (sourcesBound source start member))
      (vertex cost got next weight edge =>
        bound (cost + weight) next (closed vertex cost (Eq.trans (same vertex).flipped got) next weight edge)))

--| Dijkstra's search returns what `SearchResult` says, for any `reach` that
--| holds at each source for its starting cost and along each edge, with
--| any `index`.
theorem Graph.distancesCorrect ∀ [auto ord: Ord v] (graph: Graph v) (index: Graph.Index v := Graph.Index.none)
    (sources: List (v, Nat)) (reach: v → Nat → Prop)
    (sourcesReach: ∀ (source: v) (start: Nat) => (source, start) ∈ sources → reach source start)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight)):
    Graph.SearchResult graph sources reach (graph.distances (index := index) sources) :=
  match empty: index.size with
    | Zero => Graph.distancesWithCorrect graph Graph.mapCosts sources reach sourcesReach edgesReach
    | Succ _ =>
      let table := graph.distancesWith (Graph.indexCosts index) sources
      Graph.searchResultBySame graph sources reach
        ((Graph.indexCosts index).get table)
        (vertex => (Graph.IndexTable.toMap index table).get vertex)
        (vertex => Graph.IndexTable.getToMap index table vertex)
        (Graph.distancesWithCorrect graph (Graph.indexCosts index) sources reach sourcesReach edgesReach)

--| Each cost Dijkstra's search finds is a walk's from a source, and no walk
--| from a source costs less, with any `index`.
theorem Graph.distancesShortest ∀ [auto ord: Ord v] (graph: Graph v)
    (index: Graph.Index v := Graph.Index.none) (sources: List (v, Nat)):
    Graph.Shortest graph sources (graph.distances (index := index) sources) :=
  Graph.shortestOfResult graph sources
    (graph.distances (index := index) sources)
    (Graph.distancesCorrect graph
      (index := index)
      sources
      (graph.Reached sources)
      (Graph.reachedSources graph sources)
      (Graph.reachedEdges graph sources))

-- Breadth-first search

--| Each edge's vertex not settled yet: settled at `depth`, and put on
--| `next`.
@[tailrec]
def Graph.visitEdges [auto ord: Ord v] (depth: Nat):
    (edges: List (v, Nat)) → (settled: Map v Nat) → (next: List v) → (Map v Nat, List v)
  | [], settled, next => (settled, next)
  | [(vertex, _), ..rest], settled, next =>
    if vertex ∈ settled then Graph.visitEdges depth rest settled next
    else Graph.visitEdges depth rest (settled.insert vertex depth) [vertex, ..next]

--| What visiting edges settled stays settled.
theorem Graph.visitGrows ∀ [auto ord: Ord v] (depth: Nat) (edges: List (v, Nat)) (settled: Map v Nat) (next: List v)
    (vertex: v) (cost: Nat)
    (got: settled.get vertex = Some cost):
    (Graph.visitEdges depth edges settled next).fst.get vertex = Some cost :=
  match edges with
    | [] => got
    | [(target, weight), ..rest] =>
      match there: settled.contains target with
        | True => Graph.visitGrows depth rest settled next vertex cost got
        | False =>
          Graph.visitGrows depth rest
            (settled.insert target depth)
            [target, ..next]
            vertex
            cost
            (Map.getInsertKeeps settled target depth there vertex cost got)

--| Visiting edges lengthens the list by as many vertices as it settles.
theorem Graph.visitSize ∀ [auto ord: Ord v] (depth: Nat) (edges: List (v, Nat)) (settled: Map v Nat) (next: List v):
    (Graph.visitEdges depth edges settled next).fst.size + next.length
      = settled.size + (Graph.visitEdges depth edges settled next).snd.length :=
  match edges with
    | [] => byComputing
    | [(target, weight), ..rest] =>
      match there: settled.contains target with
        | True => Graph.visitSize depth rest settled next
        | False =>
          let after := Graph.visitSize depth rest (settled.insert target depth) [target, ..next]
          let inserted: (settled.insert target depth).size = settled.size + 1 :=
            rewrite Map.sizeInsert settled target depth, there
          arithmetic [after, inserted]

--| Visiting edges keeps what was on the list on it.
theorem Graph.visitListed ∀ [auto ord: Ord v] (depth: Nat) (edges: List (v, Nat)) (settled: Map v Nat)
    (next: List v) (vertex: v)
    (member: vertex ∈ next):
    vertex ∈ (Graph.visitEdges depth edges settled next).snd :=
  match edges with
    | [] => member
    | [(target, weight), ..rest] =>
      match there: settled.contains target with
        | True => Graph.visitListed depth rest settled next vertex member
        | False => Graph.visitListed depth rest (settled.insert target depth) [target, ..next] vertex (Inr member)

--| What visiting edges settles anew is at `depth`, and put on the list.
theorem Graph.visitNew ∀ [auto ord: Ord v] (depth: Nat) (edges: List (v, Nat)) (settled: Map v Nat) (next: List v)
    (vertex: v) (cost: Nat)
    (got: (Graph.visitEdges depth edges settled next).fst.get vertex = Some cost):
    (settled.get vertex = Some cost)
      ∨ ((cost = depth)
        ∧ ((vertex ∈ (Graph.visitEdges depth edges settled next).snd)
          ∧ (Exists Nat (weight => (vertex, weight) ∈ edges)))) :=
  match edges with
    | [] => Inl got
    | [(target, weight), ..rest] =>
      match there: settled.contains target with
        | True =>
          match Graph.visitNew depth rest settled next vertex cost got with
            | Inl old => Inl old
            | Inr (Both costs (Both listed (Witness found edge))) =>
              Inr (Both costs (Both listed (Witness found (Inr edge))))
        | False =>
          match Graph.visitNew depth rest (settled.insert target depth) [target, ..next] vertex cost got with
            | Inr (Both costs (Both listed (Witness found edge))) =>
              Inr (Both costs (Both listed (Witness found (Inr edge))))
            | Inl inserted =>
              match Map.getInsertCases settled target depth vertex cost inserted with
                | Inr old => Inl old
                | Inl (Both same costs) =>
                  Inr
                    (Both costs
                      (Both
                        (Graph.visitListed depth rest
                          (settled.insert target depth)
                          [target, ..next]
                          vertex
                          (Inl same.flipped))
                        (Witness weight (Inl (rewrite same)))))

--| What is on the list after visiting edges was on it, or wasn't settled
--| before and is now, at `depth`, an edge's vertex.
theorem Graph.visitAdded ∀ [auto ord: Ord v] (depth: Nat) (edges: List (v, Nat)) (settled: Map v Nat)
    (next: List v) (vertex: v)
    (member: vertex ∈ (Graph.visitEdges depth edges settled next).snd):
    (vertex ∈ next)
      ∨ ((settled.contains vertex = False)
        ∧ (((Graph.visitEdges depth edges settled next).fst.get vertex = Some depth)
          ∧ (Exists Nat (weight => (vertex, weight) ∈ edges)))) :=
  match edges with
    | [] => Inl member
    | [(target, weight), ..rest] =>
      match there: settled.contains target with
        | True =>
          match Graph.visitAdded depth rest settled next vertex member with
            | Inl old => Inl old
            | Inr (Both fresh (Both got (Witness found edge))) => Inr (Both fresh (Both got (Witness found (Inr edge))))
        | False =>
          match Graph.visitAdded depth rest (settled.insert target depth) [target, ..next] vertex member with
            | Inl (Inl same) =>
              rewrite <- same then
                Inr
                  (Both there
                    (Both
                      (Graph.visitGrows depth rest
                        (settled.insert target depth)
                        [target, ..next]
                        target
                        depth
                        (Map.getInsert target depth settled))
                      (Witness weight (Inl byComputing))))
            | Inl (Inr old) => Inl old
            | Inr (Both fresh (Both got (Witness found edge))) =>
              let before: settled.contains vertex = False := match was: settled.contains vertex with
                | False => byComputing
                | True =>
                  Void.impossible
                    (Bool.falseNotTrue
                      (Eq.trans fresh.flipped (Map.containsInsertKeeps settled target depth vertex was)))
              Inr (Both before (Both got (Witness found (Inr edge))))

--| After visiting edges, every edge's vertex is settled.
theorem Graph.visitCovers ∀ [auto ord: Ord v] (depth: Nat) (edges: List (v, Nat)) (settled: Map v Nat) (next: List v)
    (vertex: v) (weight: Nat)
    (member: (vertex, weight) ∈ edges):
    vertex ∈ (Graph.visitEdges depth edges settled next).fst :=
  match edges with
    | [(target, targetWeight), ..rest] =>
      let settles: ∀ (more: Map v Nat) (added: List v) => vertex ∈ more
        → vertex ∈ (Graph.visitEdges depth rest more added).fst :=
        more added there =>
          Exists.elim (Map.getOfContains more vertex there) (cost got =>
            Map.containsOfGet _ vertex cost (Graph.visitGrows depth rest more added vertex cost got))
      match there: settled.contains target with
        | True =>
          match member with
            | Inl here => settles settled next (rewrite <- Eq.cong Pair.fst here then there)
            | Inr later => Graph.visitCovers depth rest settled next vertex weight later
        | False =>
          match member with
            | Inl here =>
              settles
                (settled.insert target depth)
                [target, ..next]
                (rewrite <- Eq.cong Pair.fst here then Map.containsInsertSame settled target depth)
            | Inr later =>
              Graph.visitCovers depth rest (settled.insert target depth) [target, ..next] vertex weight later

--| One level of a breadth-first search over each vertex's `edges`: the edges
--| out of the frontier, visited. It needs no list of vertices, so it serves
--| both `Graph.breadthFirst` and the step-limited
--| [`InfiniteGraph.breadthFirstWithin`].
def Graph.visitLevel [auto ord: Ord v] (edges: v → List (v, Nat)) (depth: Nat) (frontier: List v) (settled: Map v Nat):
    (Map v Nat, List v) :=
  Graph.visitEdges depth (frontier.flatMap edges) settled []

--| A level settles exactly as many new vertices as the next frontier has.
theorem Graph.visitLevelSize ∀ [auto ord: Ord v] (edges: v → List (v, Nat)) (depth: Nat) (frontier: List v)
    (settled more: Map v Nat) (next: List v)
    (found: Graph.visitLevel edges depth frontier settled = (more, next)):
    more.size = settled.size + next.length :=
  let visited := Graph.visitSize depth (frontier.flatMap edges) settled []
  let moreIs: (Graph.visitEdges depth (frontier.flatMap edges) settled []).fst = more := Eq.cong Pair.fst found
  let nextIs: (Graph.visitEdges depth (frontier.flatMap edges) settled []).snd = next := Eq.cong Pair.snd found
  arithmetic [rewrite moreIs, nextIs at visited then visited]

--| One level of the search: the edges out of the frontier, visited.
def Graph.visitFrontier [auto ord: Ord v] (graph: Graph v) (depth: Nat) (frontier: List v) (settled: Map v Nat):
    (Map v Nat, List v) :=
  Graph.visitLevel graph.edges depth frontier settled

--| A frontier visited with vertices added leaves fewer unsettled.
theorem Graph.visitFewer ∀ [auto ord: Ord v] (graph: Graph v) (depth: Nat) (frontier: List v) (settled more: Map v Nat)
    (first: v) (rest: List v)
    (found: graph.visitFrontier depth frontier settled = (more, [first, ..rest])):
    Graph.unsettledIn graph.vertices more < Graph.unsettledIn graph.vertices settled :=
  let edges := frontier.flatMap graph.edges
  let listedFirst: first ∈ (Graph.visitEdges depth edges settled []).snd := rewrite found then Inl byComputing
  let moreIs: (Graph.visitEdges depth edges settled []).fst = more := Eq.cong Pair.fst found
  match Graph.visitAdded depth edges settled [] first listedFirst with
    | Inl none => none.impossible
    | Inr (Both fresh (Both got (Witness weight edge))) =>
      List.anyElim
        (from => (first, weight) ∈ graph.edges from)
        (Graph.unsettledIn graph.vertices more < Graph.unsettledIn graph.vertices settled)
        frontier
        (List.memFlatMapElim graph.edges (first, weight) frontier edge)
        (from inFrontier fromEdge =>
          Graph.unsettledFewer graph.vertices settled more
            (vertex there =>
              Exists.elim (Map.getOfContains settled vertex there) (cost old =>
                Map.containsOfGet more vertex cost
                  (rewrite <- moreIs then Graph.visitGrows depth edges settled [] vertex cost old)))
            first
            (graph.listed from first weight fromEdge)
            fresh
            (Map.containsOfGet more first depth (rewrite <- moreIs then got)))

--| Breadth-first search: `frontier` holds the vertices settled at `depth`.
--| The vertices their edges lead to that aren't settled yet are settled at
--| `depth + 1`, `visited` with the next frontier.
@[tailrec]
def Graph.breadthFrom [auto ord: Ord v] (graph: Graph v) (depth: Nat) (settled: Map v Nat) (frontier: List v):
    (visited: (Map v Nat, List v)) → (found: graph.visitFrontier (depth + 1) frontier settled = visited) → Map v Nat
    decreasing Graph.unsettledIn graph.vertices settled
  | (more, []), _ => more
  | (more, [first, ..rest]), found =>
    graph.breadthFrom
      (depth + 1)
      more
      [first, ..rest]
      (graph.visitFrontier (depth + 1 + 1) [first, ..rest] more)
      byComputing
      [decreasing := Graph.visitFewer graph (depth + 1) frontier settled more first rest found]

--| The fewest edges from any of the sources to each vertex reachable from
--| them, found level by level. The edges' costs are ignored, so these are
--| the least costs only for a graph whose edges each cost 1, which is what
--| [`Graph.breadthFirstCorrect`] and [`Graph.breadthFirstShortest`] assume;
--| otherwise use [`Graph.distances`].
def Graph.breadthFirst [auto ord: Ord v] (graph: Graph v) (sources: List v): Map v Nat :=
  let start := Graph.visitEdges 0 (sources.map (source => (source, 0))) Map.empty []
  graph.breadthFrom 0 start.fst start.snd (graph.visitFrontier (0 + 1) start.snd start.fst) byComputing

theorem Graph.breadthDone ∀ [auto ord: Ord v] (graph: Graph v) (depth: Nat) (settled: Map v Nat)
    (frontier: List v) (more: Map v Nat)
    (found: graph.visitFrontier (depth + 1) frontier settled = (more, [])):
    graph.breadthFrom depth settled frontier (more, []) found = more :=
  rewrite Graph.breadthFrom.unfold graph depth settled frontier (more, []) found

theorem Graph.breadthStep ∀ [auto ord: Ord v] (graph: Graph v) (depth: Nat) (settled: Map v Nat) (frontier: List v)
    (more: Map v Nat) (first: v) (rest: List v)
    (found: graph.visitFrontier (depth + 1) frontier settled = (more, [first, ..rest])):
    graph.breadthFrom depth settled frontier (more, [first, ..rest]) found
      = graph.breadthFrom
        (depth + 1)
        more
        [first, ..rest]
        (graph.visitFrontier (depth + 1 + 1) [first, ..rest] more)
        byComputing :=
  rewrite Graph.breadthFrom.unfold graph depth settled frontier (more, [first, ..rest]) found

--| What holds at each level of a breadth-first search over each vertex's
--| `edges`, for a `reach` that holds at the sources for 0 and along every
--| edge for one more. Every settled vertex is reached for its cost, at most
--| `depth`; the frontier is exactly the vertices settled at `depth`; each
--| edge out of a vertex settled below it leads to one settled for one more
--| at most; and each source is settled at 0. It needs no list of vertices,
--| so it serves both [`Graph.BreadthState`] and
--| [`InfiniteGraph.breadthFirstWithin`].
def Graph.LevelState [auto ord: Ord v] (edges: v → List (v, Nat)) (sources: List v) (reach: v → Nat → Prop) (depth: Nat)
    (settled: Map v Nat) (frontier: List v):
    Prop :=
  (∀ (vertex: v) (cost: Nat) => settled.get vertex = Some cost → (reach vertex cost) ∧ (cost ≤ depth))
    ∧ ((∀ (vertex: v) => (vertex ∈ frontier) ↔ (settled.get vertex = Some depth))
      ∧ ((∀ (vertex: v) (cost: Nat) => settled.get vertex = Some cost
        → cost < depth
        → ∀ (next: v) (weight: Nat) => (next, weight) ∈ edges vertex → Graph.Bound settled (cost + 1) next)
        ∧ (∀ (source ∈ sources) => Graph.Bound settled 0 source)))

--| What holds at each level of the search: [`Graph.LevelState`] over the
--| graph's edges.
def Graph.BreadthState [auto ord: Ord v] (graph: Graph v) (sources: List v) (reach: v → Nat → Prop) (depth: Nat)
    (settled: Map v Nat) (frontier: List v):
    Prop :=
  Graph.LevelState graph.edges sources reach depth settled frontier

--| A bound survives visiting.
theorem Graph.visitBound ∀ [auto ord: Ord v] (depth: Nat) (edges: List (v, Nat)) (settled: Map v Nat) (next: List v)
    (cost: Nat) (vertex: v)
    (bound: Graph.Bound settled cost vertex):
    Graph.Bound (Graph.visitEdges depth edges settled next).fst cost vertex :=
  Exists.elim bound (found both =>
    Witness found (Both (Graph.visitGrows depth edges settled next vertex found both.left) both.right))

--| What breadth-first search returns, whatever its edges cost: `SearchResult`
--| with each edge adding one, since the search counts edges. A `reach` that
--| holds at the sources and one more along each edge is all it needs.
def Graph.StepResult [auto ord: Ord v] (graph: Graph v) (sources: List (v, Nat))
    (reach: v → Nat → Prop) (result: Map v Nat):
    Prop :=
  (∀ (vertex: v) (cost: Nat) => result.get vertex = Some cost → reach vertex cost)
    ∧ ((∀ (source: v) (start: Nat) => (source, start) ∈ sources → Graph.Bound result start source)
      ∧ (∀ (vertex: v) (cost: Nat) => result.get vertex = Some cost
        → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → Graph.Bound result (cost + 1) next))

--| Each edge out of the frontier leads to a vertex settled for one more at
--| most, after visiting it: [`Graph.frontierClosed`] for any edge function.
theorem Graph.levelClosed ∀ [auto ord: Ord v] (edges: v → List (v, Nat)) (sources: List v) (reach: v → Nat → Prop)
    (depth: Nat) (settled: Map v Nat) (frontier: List v)
    (invariant: Graph.LevelState edges sources reach depth settled frontier) (vertex: v)
    (inFrontier: vertex ∈ frontier)
    (next: v) (weight: Nat)
    (edge: (next, weight) ∈ edges vertex):
    Graph.Bound (Graph.visitLevel edges (depth + 1) frontier settled).fst (depth + 1) next :=
  let (Both settledReach rest) := invariant
  let outgoing := frontier.flatMap edges
  let covered :=
    Graph.visitCovers
      (depth + 1)
      outgoing
      settled
      []
      next
      weight
      (List.memFlatMapIntro edges vertex (next, weight) frontier inFrontier edge)
  Exists.elim (Map.getOfContains _ next covered) (cost got =>
    match Graph.visitNew (depth + 1) outgoing settled [] next cost got with
      | Inl old => Witness cost (Both got (arithmetic [(settledReach next cost old).right]))
      | Inr (Both costs others) => Witness cost (Both got (arithmetic [costs])))

--| Each edge out of the frontier leads to a vertex settled for one more at
--| most, after visiting it.
theorem Graph.frontierClosed ∀ [auto ord: Ord v] (graph: Graph v) (sources: List v) (reach: v → Nat → Prop) (depth: Nat)
    (settled: Map v Nat) (frontier: List v)
    (invariant: Graph.BreadthState graph sources reach depth settled frontier) (vertex: v)
    (inFrontier: vertex ∈ frontier)
    (next: v) (weight: Nat)
    (edge: (next, weight) ∈ graph.edges vertex):
    Graph.Bound (graph.visitFrontier (depth + 1) frontier settled).fst (depth + 1) next :=
  Graph.levelClosed graph.edges sources reach depth settled frontier invariant vertex inFrontier next weight edge

--| With no next frontier, the search state is the search result.
theorem Graph.breadthDoneCorrect ∀ [auto ord: Ord v] (graph: Graph v) (sources: List v) (reach: v → Nat → Prop)
    (depth: Nat) (settled: Map v Nat) (frontier: List v) (more: Map v Nat)
    (found: graph.visitFrontier (depth + 1) frontier settled = (more, []))
    (invariant: Graph.BreadthState graph sources reach depth settled frontier):
    Graph.StepResult graph (sources.map (source => (source, 0))) reach more :=
  let (Both settledReach (Both atFrontier (Both closedBelow sourcesBound))) := invariant
  let edges := frontier.flatMap graph.edges
  let moreIs: (Graph.visitEdges (depth + 1) edges settled []).fst = more := Eq.cong Pair.fst found
  let nextIs: (Graph.visitEdges (depth + 1) edges settled []).snd = [] := Eq.cong Pair.snd found
  let old: ∀ (vertex: v) (cost: Nat) => more.get vertex = Some cost → settled.get vertex = Some cost :=
    vertex cost got =>
      match Graph.visitNew (depth + 1) edges settled [] vertex cost (rewrite moreIs then got) with
        | Inl was => was
        | Inr (Both costs (Both listed others)) => Void.impossible (rewrite nextIs at listed then listed)
  let grows: ∀ (cost: Nat) (vertex: v) => Graph.Bound settled cost vertex → Graph.Bound more cost vertex :=
    cost vertex bound => rewrite <- moreIs then Graph.visitBound (depth + 1) edges settled [] cost vertex bound
  Both
    (vertex cost got => And.left (settledReach vertex cost (old vertex cost got)))
    (Both
      (source start member =>
        List.anyElim
          (other => (other, 0) = (source, start))
          (Graph.Bound more start source)
          sources
          (List.memMapAny sources (source => (source, 0)) (source, start) member)
          (other inSources same =>
            rewrite <- Eq.cong Pair.snd same, <- Eq.cong Pair.fst same then
              grows 0 other (sourcesBound other inSources)))
      (vertex cost got next weight edge =>
        let was := old vertex cost got
        if below: cost < depth then grows (cost + 1) next (closedBelow vertex cost was below next weight edge)
        else
          let atDepth: cost = depth := arithmetic [(settledReach vertex cost was).right, below]
          let inFrontier := (atFrontier vertex).backward (rewrite <- atDepth then was)
          rewrite atDepth, <- moreIs then
            Graph.frontierClosed graph sources reach depth settled frontier invariant vertex inFrontier next weight
                edge))

--| One level keeps the search state: [`Graph.breadthKeeps`] for any edge
--| function.
theorem Graph.levelKeeps ∀ [auto ord: Ord v] (edges: v → List (v, Nat)) (sources: List v) (reach: v → Nat → Prop)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ edges vertex → reach next (cost + 1)) (depth: Nat)
    (settled: Map v Nat) (frontier: List v) (more: Map v Nat) (nextFrontier: List v)
    (found: Graph.visitLevel edges (depth + 1) frontier settled = (more, nextFrontier))
    (invariant: Graph.LevelState edges sources reach depth settled frontier):
    Graph.LevelState edges sources reach (depth + 1) more nextFrontier :=
  let (Both settledReach (Both atFrontier (Both closedBelow sourcesBound))) := invariant
  let outgoing := frontier.flatMap edges
  let moreIs: (Graph.visitEdges (depth + 1) outgoing settled []).fst = more := Eq.cong Pair.fst found
  let nextIs: (Graph.visitEdges (depth + 1) outgoing settled []).snd = nextFrontier := Eq.cong Pair.snd found
  let grows: ∀ (cost: Nat) (vertex: v) => Graph.Bound settled cost vertex → Graph.Bound more cost vertex :=
    cost vertex bound => rewrite <- moreIs then Graph.visitBound (depth + 1) outgoing settled [] cost vertex bound
  -- What is settled now was settled before, or is new at `depth + 1` and
  -- on the next frontier.
  let origin: ∀ (vertex: v) (cost: Nat) => more.get vertex = Some cost
    → (settled.get vertex = Some cost)
      ∨ ((cost = depth + 1) ∧ ((vertex ∈ nextFrontier) ∧ (Exists Nat (weight => (vertex, weight) ∈ outgoing)))) :=
    vertex cost got =>
      rewrite <- nextIs then Graph.visitNew (depth + 1) outgoing settled [] vertex cost (rewrite moreIs then got)
  Both
    (vertex cost got =>
      match origin vertex cost got with
        | Inl old =>
          let (Both reached below) := settledReach vertex cost old
          Both reached (arithmetic [below])
        | Inr (Both costs (Both listed (Witness weight edge))) =>
          List.anyElim
            (from => (vertex, weight) ∈ edges from)
            ((reach vertex cost) ∧ (cost ≤ depth + 1))
            frontier
            (List.memFlatMapElim edges (vertex, weight) frontier edge)
            (from inFrontier fromEdge =>
              let fromGot := (atFrontier from).forward inFrontier
              let reached := edgesReach from depth (settledReach from depth fromGot).left vertex weight fromEdge
              rewrite costs then Both reached (Nat.leRefl (depth + 1))))
    (Both
      (vertex =>
        {
          forward = listed =>
            match Graph.visitAdded (depth + 1) outgoing settled [] vertex (rewrite nextIs then listed) with
              | Inl none => none.impossible
              | Inr (Both fresh (Both got others)) => rewrite <- moreIs then got,
          backward = got =>
            match origin vertex (depth + 1) got with
              | Inl old => Void.impossible (arithmetic [And.right (settledReach vertex (depth + 1) old)])
              | Inr (Both costs (Both listed others)) => listed
        })
      (Both
        (vertex cost got below next weight edge =>
          match origin vertex cost got with
            | Inr (Both costs others) => Void.impossible (arithmetic [costs, below])
            | Inl old =>
              if lower: cost < depth then grows (cost + 1) next (closedBelow vertex cost old lower next weight edge)
              else
                let atDepth: cost = depth := arithmetic [below, lower]
                let inFrontier := (atFrontier vertex).backward (rewrite <- atDepth then old)
                rewrite atDepth, <- moreIs then
                  Graph.levelClosed edges sources reach depth settled frontier invariant vertex inFrontier next weight
                      edge)
        (source member => grows 0 source (sourcesBound source member))))

--| One level keeps the search state.
theorem Graph.breadthKeeps ∀ [auto ord: Ord v] (graph: Graph v) (sources: List v) (reach: v → Nat → Prop)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + 1)) (depth: Nat)
    (settled: Map v Nat) (frontier: List v) (more: Map v Nat) (nextFrontier: List v)
    (found: graph.visitFrontier (depth + 1) frontier settled = (more, nextFrontier))
    (invariant: Graph.BreadthState graph sources reach depth settled frontier):
    Graph.BreadthState graph sources reach (depth + 1) more nextFrontier :=
  Graph.levelKeeps graph.edges sources reach edgesReach depth settled frontier more nextFrontier found invariant

--| The search returns what `SearchResult` says, from any search state.
theorem Graph.breadthFromCorrect ∀ [auto ord: Ord v] (graph: Graph v) (sources: List v) (reach: v → Nat → Prop)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + 1)) (depth: Nat)
    (settled: Map v Nat) (frontier: List v) (visited: (Map v Nat, List v))
    (found: graph.visitFrontier (depth + 1) frontier settled = visited)
    (invariant: Graph.BreadthState graph sources reach depth settled frontier):
    Graph.StepResult graph
      (sources.map (source => (source, 0)))
      reach
      (graph.breadthFrom depth settled frontier visited found)
    decreasing Graph.unsettledIn graph.vertices settled
:=
  match visited with
    | (more, []) =>
      rewrite Graph.breadthDone graph depth settled frontier more found then
        Graph.breadthDoneCorrect graph sources reach depth settled frontier more found invariant
    | (more, [first, ..rest]) =>
      rewrite Graph.breadthStep graph depth settled frontier more first rest found then
        Graph.breadthFromCorrect graph sources reach edgesReach
          (depth + 1)
          more
          [first, ..rest]
          (graph.visitFrontier (depth + 1 + 1) [first, ..rest] more)
          byComputing
          (Graph.breadthKeeps graph sources reach edgesReach depth settled frontier more
            [first, ..rest]
            found
            invariant)
          [decreasing := Graph.visitFewer graph (depth + 1) frontier settled more first rest found]

--| The sources settled at 0, and the first frontier: where a breadth-first
--| search starts.
def Graph.levelSources [auto ord: Ord v] (sources: List v): (Map v Nat, List v) :=
  Graph.visitEdges 0 (sources.map (source => (source, 0))) Map.empty []

--| A breadth-first search over any `edges` starts in its level state, for a
--| `reach` that holds at each source for 0.
theorem Graph.levelStart ∀ [auto ord: Ord v] (edges: v → List (v, Nat)) (sources: List v)
    (reach: v → Nat → Prop) (sourcesReach: ∀ (source ∈ sources) => reach source 0):
    Graph.LevelState edges sources reach 0 (Graph.levelSources sources).fst (Graph.levelSources sources).snd :=
  let starts := sources.map (source => (source, 0))
  let start := Graph.levelSources sources
  let fromSource: ∀ (vertex: v) (weight: Nat) => (vertex, weight) ∈ starts → vertex ∈ sources := vertex weight member =>
    List.anyElim
      (source => (source, 0) = (vertex, weight))
      (vertex ∈ sources)
      sources
      (List.memMapAny sources (source => (source, 0)) (vertex, weight) member)
      (source inSources same => rewrite <- Eq.cong Pair.fst same then inSources)
  let origin: ∀ (vertex: v) (cost: Nat) => start.fst.get vertex = Some cost
    → (cost = 0) ∧ ((vertex ∈ start.snd) ∧ (vertex ∈ sources)) :=
    vertex cost got =>
      match Graph.visitNew 0 starts Map.empty [] vertex cost got with
        | Inl none => (Option.noneNotSome cost none).impossible
        | Inr (Both costs (Both listed (Witness weight edge))) =>
          Both costs (Both listed (fromSource vertex weight edge))
  Both
    (vertex cost got =>
      let (Both costs (Both listed inSources)) := origin vertex cost got
      rewrite costs then Both (sourcesReach vertex inSources) (Nat.leRefl 0))
    (Both
      (vertex =>
        {
          forward = listed =>
            match Graph.visitAdded 0 starts Map.empty [] vertex listed with
              | Inl none => none.impossible
              | Inr (Both fresh (Both got others)) => got,
          backward = got => And.left (origin vertex 0 got).right
        })
      (Both (vertex cost got below => Void.impossible (arithmetic [below])) (source member =>
        let covered :=
          Graph.visitCovers 0 starts Map.empty [] source 0 (List.memMap sources source member (other => (other, 0)))
        Exists.elim (Map.getOfContains _ source covered) (cost got =>
          Witness cost (Both got (arithmetic [(origin source cost got).left]))))))

--| Breadth-first search returns what `StepResult` says, whatever its edges
--| cost, for any `reach` that holds at each source for 0 and one more along
--| each edge.
theorem Graph.breadthFirstSteps ∀ [auto ord: Ord v] (graph: Graph v) (sources: List v) (reach: v → Nat → Prop)
    (sourcesReach: ∀ (source ∈ sources) => reach source 0)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + 1)):
    Graph.StepResult graph (sources.map (source => (source, 0))) reach (graph.breadthFirst sources) :=
  let start := Graph.levelSources sources
  Graph.breadthFromCorrect graph sources reach edgesReach 0 start.fst start.snd
    (graph.visitFrontier (0 + 1) start.snd start.fst)
    byComputing
    (Graph.levelStart graph.edges sources reach sourcesReach)

--| Breadth-first search returns what `SearchResult` says, for a graph whose
--| edges each cost 1 and any `reach` that holds at each source for 0 and
--| along each edge.
theorem Graph.breadthFirstCorrect ∀ [auto ord: Ord v] (graph: Graph v) (sources: List v) (reach: v → Nat → Prop)
    (sourcesReach: ∀ (source ∈ sources) => reach source 0)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight))
    (unit: ∀ (vertex next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → weight = 1):
    Graph.SearchResult graph (sources.map (source => (source, 0))) reach (graph.breadthFirst sources) :=
  let (Both settledReach (Both sourcesBound closed)) :=
    Graph.breadthFirstSteps graph sources reach sourcesReach (vertex cost reached next weight edge =>
      rewrite unit vertex next weight edge at edgesReach vertex cost reached next weight edge)
  Both settledReach
    (Both sourcesBound (vertex cost got next weight edge =>
      rewrite unit vertex next weight edge then closed vertex cost got next weight edge))

--| On a graph whose edges each cost 1, each count breadth-first search finds
--| is a walk's from a source, and no walk from a source has fewer edges.
theorem Graph.breadthFirstShortest ∀ [auto ord: Ord v] (graph: Graph v) (sources: List v)
    (unit: ∀ (vertex next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → weight = 1):
    Graph.Shortest graph (sources.map (source => (source, 0))) (graph.breadthFirst sources) :=
  let starts := sources.map (source => (source, 0))
  Graph.shortestOfResult graph starts
    (graph.breadthFirst sources)
    (Graph.breadthFirstCorrect graph sources
      (graph.Reached starts)
      (source member =>
        Graph.reachedSources graph starts source 0 (List.memMap sources source member (other => (other, 0))))
      (Graph.reachedEdges graph starts)
      unit)

--| Some walk from one of the `sources` ends at `vertex`: it can be reached,
--| however much the walk costs.
def Graph.Reachable (graph: Graph v) (sources: List v) (vertex: v): Prop :=
  Exists v (source => Exists (List (v, Nat)) (path => (source ∈ sources) ∧ (graph.Walk source path vertex)))

--| The vertices reachable from `sources` (the sources themselves included),
--| whatever the edges cost: [`Graph.reachableIff`] says `contains` is
--| [`Graph.Reachable`]. It is the keys of breadth-first search
--| ([`Graph.breadthFirst`]), which ignores the costs and so does a set
--| operation or two per edge rather than Dijkstra's queue work.
def Graph.reachable [auto ord: Ord v] (graph: Graph v) (sources: List v): Set v := (graph.breadthFirst sources).keySet

--| A walk from a vertex with a value in `result` ends at one, when each edge
--| out of a vertex with a value leads to one.
theorem Graph.valueAlong ∀ [auto ord: Ord v] (graph: Graph v) (result: Map v Nat)
    (closed: ∀ (vertex: v) (cost: Nat) => result.get vertex = Some cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → Graph.Bound result (cost + 1) next):
    ∀ (start: v) => Exists Nat (cost => result.get start = Some cost)
      → ∀ (path: List (v, Nat)) (finish: v) => graph.Walk start path finish
        → Exists Nat (cost => result.get finish = Some cost)
  | start, has, [], finish, walked => rewrite <- walked then has
  | start, has, [(next, weight), ..rest], finish, (Both edge later) =>
    let (Witness cost got) := has
    let (Witness found (Both gotNext le)) := closed start cost got next weight edge
    Graph.valueAlong graph result closed next (Witness found gotNext) rest finish later

--| The vertices `Graph.reachable` returns are exactly those a walk from a
--| source ends at.
theorem Graph.reachableIff ∀ [auto ord: Ord v] (graph: Graph v) (sources: List v) (vertex: v):
    (vertex ∈ graph.reachable sources) ↔ graph.Reachable sources vertex :=
  let result :=
    Graph.breadthFirstSteps graph sources
      (vertex cost => graph.Reachable sources vertex)
      (source member => Witness source (Witness [] (Both member byComputing)))
      (vertex cost (Witness source (Witness path (Both member walked))) next weight edge =>
        Witness source
          (Witness
            (path ++ [(next, weight)])
            (Both member (Graph.walkSnoc graph source path vertex walked next weight edge))))
  let (Both settledReach (Both sourcesBound closed)) := result
  {
    forward = there =>
      let (Witness cost got) :=
        Map.getOfContains _ vertex
          (Eq.trans (Eq.flipped (Map.containsKeySet (graph.breadthFirst sources) vertex)) there)
      settledReach vertex cost got,
    backward = (Witness source (Witness path (Both inSources walked))) =>
      let (Witness start (Both got bound)) :=
        sourcesBound source 0 (List.memMap sources source inSources (other => (other, 0)))
      let (Witness cost gotEnd) :=
        Graph.valueAlong graph (graph.breadthFirst sources) closed source (Witness start got) path vertex walked
      Eq.trans (Map.containsKeySet (graph.breadthFirst sources) vertex) (Map.containsOfGet _ vertex cost gotEnd)
  }
