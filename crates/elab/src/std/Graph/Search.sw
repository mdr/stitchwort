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
--| graph's listed `vertices`: each round finds one more of them, or finds one
--| for less, or shrinks the queue. A graph with no such list, whose vertices may be infinitely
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
                    arithmetic))))))))

-- The spec

--| `vertex` is settled for no more than `cost`.
def Graph.Bound [auto ord: Ord v] (settled: Map v Nat) (cost: Nat) (vertex: v): Prop :=
  Exists Nat (found => (settled.get vertex = Some found) ∧ (found ≤ cost))

--| A bound still holds for a larger cost.
theorem Graph.boundWeaken ∀ [auto ord: Ord v] (settled: Map v Nat) (cost more: Nat) (vertex: v)
    (bound: Graph.Bound settled cost vertex)
    (le: cost ≤ more):
    Graph.Bound settled more vertex :=
  Exists.elim bound (found both => Witness found (Both both.left (arithmetic [both.right])))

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
--| least cost it has found for each vertex. `get` is the cost the table has for a vertex, if any; `set` gives a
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

--| The cost a cell of a [`Numbering.Table`] holds: none for 0, and `cost` for
--| `cost + 1`. A cell is a plain number, which an array holds without
--| allocating, and since costs are stored one up, no cost, however large, is
--| taken for none.
def Numbering.Table.cellCost: (cell: Nat) → Option Nat
  | Zero => None
  | Succ cost => Some cost

--| [`Numbering.entries`] of cells that hold numbers.
def Numbering.cellEntries (numbering: Numbering v): (start: Nat) → (cells: List Nat) → List (v, Nat)
  | _, [] => []
  | start, [Zero, ..rest] => numbering.cellEntries (start + 1) rest
  | start, [Succ cost, ..rest] =>
    match numbering.decode start with
      | Some vertex => [(vertex, cost), ..numbering.cellEntries (start + 1) rest]
      | None => numbering.cellEntries (start + 1) rest

--| They are the entries of the costs in the cells.
theorem Numbering.cellEntriesIs ∀ (numbering: Numbering v) (start: Nat) (cells: List Nat):
    numbering.cellEntries start cells = numbering.entries start (cells.map Numbering.Table.cellCost) :=
  match cells with
    | [] => byComputing
    | [Zero, ..rest] => numbering.cellEntriesIs (start + 1) rest
    | [Succ cost, ..rest] =>
      match numbering.decode start with
        | None => numbering.cellEntriesIs (start + 1) rest
        | Some vertex => Eq.cong (Cons (vertex, cost)) (numbering.cellEntriesIs (start + 1) rest)

--| Costs by vertex for [`Graph.numberedCosts`]: a cell for each number below
--| the numbering's size, holding the cost of the vertex with that number if it
--| has one ([`Numbering.Table.cellCost`]), and a map for the vertices without
--| a number. The proofs are erased at run time.
type Numbering.Table (v: Type) (numbering: Numbering v) [auto ord: Ord v] = {
  cells: Array Nat,
  rest: Map v Nat,
  --| There is a cell for every number.
  sized: cells.size = numbering.size,
  --| A cell with a cost belongs to the vertex its number decodes to.
  numbered: ∀ (i cost: Nat) (vertex: v) => Numbering.Table.cellCost (cells.getOr i 0) = Some cost
    → numbering.decode i = Some vertex
    → numbering.number vertex = Some i,
  --| The map has only vertices without a number.
  unnumbered: ∀ (vertex: v) => rest.contains vertex = True → numbering.number vertex = None
}

--| The table with no costs.
def Numbering.Table.empty [auto ord: Ord v] (numbering: Numbering v): Numbering.Table v numbering := {
  cells = Array.replicate numbering.size 0,
  rest = Map.empty,
  sized = Array.sizeReplicate numbering.size 0,
  numbered = i cost vertex there decoded =>
    Void.impossible (Option.noneNotSome cost (rewrite Array.getOrReplicate numbering.size 0 i at there then there)),
  unnumbered = vertex there => cases
}

--| The cost the table has for `vertex`: its cell's, or the map's for a vertex
--| without a number.
@[noReceiver]
def Numbering.Table.get [auto ord: Ord v] (numbering: Numbering v)
    (table: Numbering.Table v numbering) (vertex: v):
    Option Nat :=
  match numbering.number vertex with
    | Some i => Numbering.Table.cellCost (table.cells.getOr i 0)
    | None => table.rest.get vertex

--| Setting a numbered vertex's cell keeps every cell with a cost belonging
--| to its vertex.
theorem Numbering.Table.setNumbered ∀ (numbering: Numbering v) (cells: Array Nat)
    (kept: ∀ (i cost: Nat) (vertex: v) => Numbering.Table.cellCost (cells.getOr i 0) = Some cost
      → numbering.decode i = Some vertex
      → numbering.number vertex = Some i)
    (vertex: v) (cost i: Nat)
    (numbered: numbering.number vertex = Some i)
    (j found: Nat) (other: v)
    (there: Numbering.Table.cellCost ((cells.set i (cost + 1)).getOr j 0) = Some found)
    (decoded: numbering.decode j = Some other):
    numbering.number other = Some j :=
  if same: j = i then
    let isVertex: other = vertex :=
      Option.someInjective (Eq.trans decoded.flipped (rewrite same then numbering.roundTrip vertex i numbered))
    rewrite isVertex, same then numbered
  else kept j found other (rewrite Array.getOrSetOther cells i (cost + 1) j 0 same at there then there) decoded

--| Putting a vertex without a number in the map keeps the map to such
--| vertices.
theorem Numbering.Table.insertUnnumbered ∀ [auto ord: Ord v] (numbering: Numbering v) (rest: Map v Nat)
    (kept: ∀ (vertex ∈ rest) => numbering.number vertex = None)
    (vertex: v) (cost: Nat)
    (unnumbered: numbering.number vertex = None) (other: v)
    (there: other ∈ rest.insert vertex cost):
    numbering.number other = None :=
  match same: other == vertex with
    | True => rewrite same.read then unnumbered
    | False => kept other (rewrite Map.getInsertOther vertex cost other same.read rest at there then there)

--| The table with `vertex` given `cost`. The array is changed in place when
--| nothing else holds the table.
@[noReceiver]
def Numbering.Table.set [auto ord: Ord v] (numbering: Numbering v)
    (table: Numbering.Table v numbering)
    (vertex: v) (cost: Nat):
    Numbering.Table v numbering :=
  Numbering.Table.setAt numbering table vertex cost (numbering.number vertex) byComputing

--| `set`, given the vertex's number.
@[noReceiver]
def Numbering.Table.setAt [auto ord: Ord v] (numbering: Numbering v)
    (table: Numbering.Table v numbering)
    (vertex: v) (cost: Nat):
    (number: Option Nat) → numbering.number vertex = number → Numbering.Table v numbering
  | Some i, numbered =>
    -- Taken apart rather than projected, so that the array is moved out of
    -- the table and changed in place: projecting `cells` and then `rest`
    -- would leave the table holding the array while `set` runs.
    match table with
      | { cells, rest, sized, numbered = kept, unnumbered } => {
        cells = cells.set i (cost + 1),
        rest,
        sized = rewrite Array.sizeSet cells i (cost + 1) then sized,
        numbered = Numbering.Table.setNumbered numbering cells kept vertex cost i numbered,
        unnumbered
      }
  | None, numbered =>
    match table with
      | { cells, rest, sized, numbered = kept, unnumbered = restKept } => {
        cells,
        rest = rest.insert vertex cost,
        sized,
        numbered = kept,
        unnumbered = Numbering.Table.insertUnnumbered numbering rest restKept vertex cost numbered
      }

--| A vertex has the cost it was last set to.
theorem Numbering.Table.getSetAt ∀ [auto ord: Ord v] (numbering: Numbering v)
    (table: Numbering.Table v numbering)
    (vertex: v) (cost: Nat) (number: Option Nat)
    (numbered: numbering.number vertex = number):
    Numbering.Table.get numbering (Numbering.Table.setAt numbering table vertex cost number numbered) vertex
      = Some cost :=
  match number with
    | Some i =>
      rewrite numbered,
          Array.getOrSet table.cells i (cost + 1) 0 (rewrite table.sized then numbering.below vertex i numbered)
    | None => rewrite numbered then Map.getInsert vertex cost table.rest

--| Setting one vertex's cost leaves every other vertex's as it was.
theorem Numbering.Table.getSetAtOther ∀ [auto ord: Ord v] (numbering: Numbering v)
    (table: Numbering.Table v numbering)
    (vertex: v) (cost: Nat) (other: v)
    (apart: other ≠ vertex) (number: Option Nat)
    (numbered: numbering.number vertex = number):
    Numbering.Table.get numbering (Numbering.Table.setAt numbering table vertex cost number numbered) other
      = Numbering.Table.get numbering table other :=
  match number with
    | Some i =>
      match otherNumbered: numbering.number other with
        | Some j =>
          Eq.cong Numbering.Table.cellCost
            (Array.getOrSetOther table.cells i (cost + 1) j 0 (same =>
              apart (Numbering.distinct numbering otherNumbered (rewrite <- same at numbered then numbered))))
        | None => byComputing
    | None =>
      match otherNumbered: numbering.number other with
        | Some j => byComputing
        | None => Map.getInsertOther vertex cost other apart table.rest

--| Costs kept by number in an array, for the vertices `numbering` numbers, and in
--| a `Map` for the rest: what [`Graph.distances`] uses when given a numbering.
def Graph.numberedCosts [auto ord: Ord v] (numbering: Numbering v): Graph.Costs v (Numbering.Table v numbering) := {
  empty = Numbering.Table.empty numbering,
  get = table vertex => Numbering.Table.get numbering table vertex,
  set = table vertex cost => Numbering.Table.set numbering table vertex cost,
  getEmpty = vertex =>
    match numbered: numbering.number vertex with
      | Some i => Eq.cong Numbering.Table.cellCost (Array.getOrReplicate numbering.size 0 i)
      | None => Map.getEmpty vertex,
  getSet = table vertex cost =>
    Numbering.Table.getSetAt numbering table vertex cost (numbering.number vertex) byComputing,
  getSetOther = table vertex cost other apart =>
    Numbering.Table.getSetAtOther numbering table vertex cost other apart (numbering.number vertex) byComputing
}

--| The table as a map: the cells with a cost in order of their numbers,
--| with the vertices their numbers decode to, then the vertices without a
--| number. When the numbers follow the vertices' order, as a grid's do row by
--| row, the map is built in O(n).
@[noReceiver]
def Numbering.Table.toMap [auto ord: Ord v] (numbering: Numbering v) (table: Numbering.Table v numbering): Map v Nat :=
  (numbering.cellEntries 0 table.cells.toList ++ table.rest.toList).toMap

--| The map has what the table has.
theorem Numbering.Table.getToMap ∀ [auto ord: Ord v] (numbering: Numbering v)
    (table: Numbering.Table v numbering) (vertex: v):
    (Numbering.Table.toMap numbering table).get vertex = Numbering.Table.get numbering table vertex :=
  let costs := table.cells.toList.map Numbering.Table.cellCost
  let costAt: ∀ (j: Nat) => costs.getOr j None = Numbering.Table.cellCost (table.cells.getOr j 0) := j =>
    List.getOrMap table.cells.toList j 0 Numbering.Table.cellCost
  let entries := numbering.entries 0 costs
  let restGot := Map.lookupLastToList table.rest vertex
  let cellsNumbered: ∀ (j cost: Nat) (other: v) => costs.getOr j None = Some cost
    → numbering.decode (0 + j) = Some other
    → numbering.number other = Some (0 + j) :=
    j cost other there decoded => table.numbered j cost other (rewrite costAt j at there then there) decoded
  rewrite numbering.cellEntriesIs 0 table.cells.toList, Map.getFromList vertex (entries ++ table.rest.toList) then
    match numberedAs: numbering.number vertex with
      | None =>
        match got: table.rest.get vertex with
          | Some cost => Map.lookupLastAppendRight vertex table.rest.toList (Eq.trans restGot got) entries
          | None =>
            Eq.trans
              (Map.lookupLastAppendLeft vertex table.rest.toList (Eq.trans restGot got) entries)
              (numbering.lookupEntriesOff vertex 0 costs cellsNumbered (j same =>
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
        rewrite Map.lookupLastAppendLeft vertex table.rest.toList (Eq.trans restGot restMissing) entries then
          Eq.trans (numbering.lookupEntriesAt vertex 0 costs i cellsNumbered numberedAs) (costAt i)

--| Cells of costs as a map from the vertices they are numbered by.
def Numbering.cellsToMap [auto ord: Ord v] (numbering: Numbering v) (cells: Array Nat): Map v Nat :=
  (numbering.cellEntries 0 cells.toList).toMap

--| The map has what the cells have, for a numbered vertex, and nothing else.
theorem Numbering.getCellsToMap ∀ [auto ord: Ord v] (numbering: Numbering v) (cells: Array Nat)
    (sized: cells.size = numbering.size)
    (vertex: v) (cost: Nat):
    ((numbering.cellsToMap cells).get vertex = Some cost)
      ↔ (∃ (i: Nat) => (numbering.number vertex = Some i) ∧ (Numbering.Table.cellCost (cells.getOr i 0) = Some cost)) :=
  let costs := cells.toList.map Numbering.Table.cellCost
  let costAt: ∀ (j: Nat) => costs.getOr j None = Numbering.Table.cellCost (cells.getOr j 0) := j =>
    List.getOrMap cells.toList j 0 Numbering.Table.cellCost
  let cellsNumbered: ∀ (j cost: Nat) (other: v) => costs.getOr j None = Some cost
    → numbering.decode (0 + j) = Some other
    → numbering.number other = Some (0 + j) :=
    j cost other there decoded =>
      if inside: j < cells.size then
        let (Witness owner numbered) := numbering.onto j (rewrite <- sized then inside)
        let same: owner = other :=
          Option.someInjective (Eq.trans (numbering.roundTrip owner j numbered).flipped decoded)
        rewrite <- same then numbered
      else
        let none: None = Some cost :=
          rewrite costAt j, List.getOrPast cells.toList j 0 (Nat.leOfNotLt j cells.size inside) at there then there
        (Option.noneNotSome cost none).impossible
  rewrite Map.getFromList vertex (numbering.cellEntries 0 cells.toList), numbering.cellEntriesIs 0 cells.toList then
    match numberedAs: numbering.number vertex with
      | None =>
        rewrite numbering.lookupEntriesOff vertex 0 costs cellsNumbered (j same =>
              Option.noneNotSome (0 + j) (Eq.trans numberedAs.flipped same)) then
          {
            forward = none => (Option.noneNotSome cost none).impossible,
            backward = (Witness i (Both none _)) => (Option.noneNotSome i none).impossible
          }
      | Some i =>
        rewrite numbering.lookupEntriesAt vertex 0 costs i cellsNumbered numberedAs, costAt i then
          {
            forward = got => Witness i (Both byComputing got),
            backward = (Witness j (Both same got)) => rewrite Option.someInjective same then got
          }

-- Dijkstra's algorithm

--| `Nat.LexLess` chains.
theorem Nat.lexLessTrans ∀ [a1 a2 b1 b2 c1 c2: Nat]
    (first: Nat.LexLess a1 a2 b1 b2)
    (second: Nat.LexLess b1 b2 c1 c2):
    Nat.LexLess a1 a2 c1 c2 :=
  match first, second with
    | Nat.LexLess.First less, Nat.LexLess.First more => Nat.LexLess.First (arithmetic)
    | Nat.LexLess.First less, Nat.LexLess.Second same more => Nat.LexLess.First (arithmetic)
    | Nat.LexLess.Second same less, Nat.LexLess.First more => Nat.LexLess.First (arithmetic)
    | Nat.LexLess.Second same less, Nat.LexLess.Second same2 more =>
      Nat.LexLess.Second (Eq.trans same same2) (arithmetic)

--| A sum whose terms are no larger is no larger.
theorem List.sumByLeMem ∀ (xs: List a) (f g: a → Nat) (most: ∀ (x ∈ xs) => f x ≤ g x): xs.sumBy f ≤ xs.sumBy g :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.sumByCons rest x f, List.sumByCons rest x g then
        arithmetic [most x (Inl byComputing), List.sumByLeMem rest f g (z m => most z (Inr m))]

--| A sum whose terms are no larger, and one of them smaller, is smaller.
theorem List.sumByLtMem ∀ (xs: List a) (f g: a → Nat)
    (most: ∀ (x ∈ xs) => f x ≤ g x) (y: a)
    (member: y ∈ xs)
    (less: f y < g y):
    xs.sumBy f < xs.sumBy g :=
  match xs, member with
    | [], none => none.impossible
    | [x, ..rest], Inl same =>
      rewrite List.sumByCons rest x f, List.sumByCons rest x g, same then
        arithmetic [List.sumByLeMem rest f g (z m => most z (Inr m))]
    | [x, ..rest], Inr later =>
      rewrite List.sumByCons rest x f, List.sumByCons rest x g then
        arithmetic [most x (Inl byComputing), List.sumByLtMem rest f g (z m => most z (Inr m)) y later less]

--| `Graph.Bound` for costs read by `get`: `vertex` has a cost of no more
--| than `cost`.
def Graph.BoundBy (get: v → Option Nat) (cost: Nat) (vertex: v): Prop :=
  Exists Nat (found => (get vertex = Some found) ∧ (found ≤ cost))

--| A bound still holds for a larger cost.
theorem Graph.boundByWeaken ∀ (get: v → Option Nat) (cost more: Nat) (vertex: v)
    (bound: Graph.BoundBy get cost vertex)
    (le: cost ≤ more):
    Graph.BoundBy get more vertex :=
  Exists.elim bound (found both => Witness found (Both both.left (arithmetic [both.right])))

--| `Graph.SearchResult` for a result read by `get`, as the search over any
--| cost table proves it. At [`Graph.mapCosts`] it is `SearchResult` itself.
def Graph.SearchResultBy (graph: Graph v) (sources: List (v, Nat)) (reach: v → Nat → Prop) (get: v → Option Nat):
    Prop :=
  (∀ (vertex: v) (cost: Nat) => get vertex = Some cost → reach vertex cost)
    ∧ ((∀ (source: v) (start: Nat) => (source, start) ∈ sources → Graph.BoundBy get start source)
      ∧ (∀ (vertex: v) (cost: Nat) => get vertex = Some cost
        → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → Graph.BoundBy get (cost + weight) next))

--| How many of `vertices` the table has no cost for.
def Graph.unfoundIn (costs: Graph.Costs v t) (vertices: List v) (best: t): Nat :=
  vertices.count (vertex => !costs.has best vertex)

--| The costs the table has for `vertices`, added up.
def Graph.totalCost (costs: Graph.Costs v t) (vertices: List v) (best: t): Nat :=
  vertices.sumBy (vertex => (costs.get best vertex).getOrElse 0)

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

--| Improving the cost of one of `vertices` finds one more of them, or leaves
--| as many unfound and lowers their total cost.
theorem Graph.improveSmaller ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (vertices: List v) (best: t)
    (vertex: v) (total: Nat)
    (listed: vertex ∈ vertices)
    (better: Graph.improves costs best vertex total = True):
    Nat.LexLess
      (Graph.unfoundIn costs vertices (costs.set best vertex total))
      (Graph.totalCost costs vertices (costs.set best vertex total))
      (Graph.unfoundIn costs vertices best)
      (Graph.totalCost costs vertices best) :=
  let more := costs.set best vertex total
  match got: costs.get best vertex with
    | None =>
      let unfound: costs.has best vertex = False := rewrite got
      Nat.LexLess.First
        (List.countLtMem vertices
          (other => !costs.has more other)
          (other => !costs.has best other)
          (other _ missing =>
            match there: costs.has best other with
              | True => rewrite costs.hasSetKeeps best vertex total there at missing then missing
              | False => byComputing)
          vertex
          listed
          (rewrite unfound)
          (rewrite costs.hasSetSame best vertex total))
    | Some known =>
      let less := Graph.improvesTrue costs best vertex total better known got
      Nat.LexLess.Second
        (List.countCong vertices (other => !costs.has more other) (other => !costs.has best other) (other =>
          match same: other == vertex with
            | True => rewrite same.read, costs.hasSetSame best vertex total, costs.hasOfGet got
            | False => rewrite costs.getSetOther best vertex total other same.read))
        (List.sumByLtMem vertices
          (other => (costs.get more other).getOrElse 0)
          (other => (costs.get best other).getOrElse 0)
          (other _ =>
            match same: other == vertex with
              | True => rewrite same.read, costs.getSet best vertex total, got then arithmetic
              | False => rewrite costs.getSetOther best vertex total other same.read then Nat.leRefl _)
          vertex
          listed
          (rewrite costs.getSet best vertex total, got then less))

--| Whether `cost` is the cost `best` has for `vertex`. A queued pair for
--| which it isn't was left behind by a cheaper one for its vertex.
def Graph.isBest (costs: Graph.Costs v t) (best: t) (vertex: v) (cost: Nat): Bool := match costs.get best vertex with
  | None => False
  | Some known => known == cost

--| Each edge leads to a vertex it gets to for less than `best` has, at `cost`
--| plus the edge's: the vertex queued at that cost, and the cost kept in
--| `best`.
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
    (there: (total, vertex) ∈ (Graph.relaxEdges costs cost edges queue best).fst):
    ((total, vertex) ∈ queue) ∨ (Exists Nat (weight => ((vertex, weight) ∈ edges) ∧ (total = cost + weight))) :=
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
    (costs.get best vertex = Some found) ∨ ((found, vertex) ∈ (Graph.relaxEdges costs cost edges queue best).fst) :=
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
              Witness found (Both final (arithmetic))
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
            Witness found (Both final (arithmetic))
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
    (there: (other, otherVertex) ∈ queue):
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

--| How many pairs the queue popped as `popped` held.
def Graph.poppedSize [auto ord: Ord v] (popped: Option ((Nat, v), Set (Nat, v))): Nat := match popped with
  | None => 0
  | Some (_, rest) => rest.size + 1

--| Popping a queue tells of no more pairs than it holds.
theorem Graph.poppedSizeAtMost ∀ [auto ord: Ord v] (queue: Set (Nat, v)): Graph.poppedSize queue.popMin ≤ queue.size :=
  match found: queue.popMin with
    | None => byComputing
    | Some (least, rest) => Set.sizePopMin queue least rest found

--| Relaxing edges that lead to `vertices` improves the cost of one of them, or
--| changes nothing.
theorem Graph.relaxSmaller ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (vertices: List v) (cost: Nat)
    (edges: List (v, Nat)) (queue: Set (Nat, v)) (best: t)
    (listed: ∀ (next: v) (weight: Nat) => (next, weight) ∈ edges → next ∈ vertices):
    Nat.LexLess
      (Graph.unfoundIn costs vertices (Graph.relaxEdges costs cost edges queue best).snd)
      (Graph.totalCost costs vertices (Graph.relaxEdges costs cost edges queue best).snd)
      (Graph.unfoundIn costs vertices best)
      (Graph.totalCost costs vertices best)
      ∨ (Graph.relaxEdges costs cost edges queue best = (queue, best)) :=
  match edges with
    | [] => Inr byComputing
    | [(next, weight), ..rest] =>
      let restListed: ∀ (other: v) (otherWeight: Nat) => (other, otherWeight) ∈ rest → other ∈ vertices :=
        other otherWeight member => listed other otherWeight (Inr member)
      match better: Graph.improves costs best next (cost + weight) with
        | False => Graph.relaxSmaller costs vertices cost rest queue best restListed
        | True =>
          let first :=
            Graph.improveSmaller costs vertices best next (cost + weight) (listed next weight (Inl byComputing)) better
          match Graph.relaxSmaller costs vertices cost rest
            (queue.insert (cost + weight, next))
            (costs.set best next (cost + weight))
            restListed with
            | Inl later => Inl (Nat.lexLessTrans later first)
            | Inr same => Inl (rewrite same then first)

--| Relaxing a popped vertex's edges finds one more of the graph's vertices,
--| or finds one for less, or leaves a shorter queue: why the search ends.
theorem Graph.expandSmaller ∀ [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (cost: Nat) (vertex: v)
    (rest: Set (Nat, v)) (best: t):
    Nat.LexLess3
      (Graph.unfoundIn costs graph.vertices (Graph.relaxEdges costs cost (graph.edges vertex) rest best).snd)
      (Graph.totalCost costs graph.vertices (Graph.relaxEdges costs cost (graph.edges vertex) rest best).snd)
      (Graph.poppedSize (Graph.relaxEdges costs cost (graph.edges vertex) rest best).fst.popMin)
      (Graph.unfoundIn costs graph.vertices best)
      (Graph.totalCost costs graph.vertices best)
      (rest.size + 1) :=
  match Graph.relaxSmaller costs graph.vertices cost (graph.edges vertex) rest best (graph.listed vertex) with
    | Inl (Nat.LexLess.First fewer) => Nat.LexLess3.First fewer
    | Inl (Nat.LexLess.Second same less) => Nat.LexLess3.Second same less
    | Inr same =>
      rewrite same then Nat.LexLess3.Third byComputing byComputing (arithmetic [Graph.poppedSizeAtMost rest])

--| Dijkstra's algorithm, with its costs in a table of `costs`: `popped` is
--| the least (cost, vertex) pair still to look at with the rest of the
--| queue, or nothing when the queue is empty; `best` the least cost found for
--| each vertex so far, which is the least each has been queued at. The popped
--| pair queues the vertices its edges get to for less than `best` has. A
--| pair left behind by a cheaper one for its vertex is dropped when popped.
--| The queue it was popped from is not an argument: that would keep the
--| queue alive while `rest` is popped and pushed to, so none of its cells
--| could be updated in place.
@[tailrec]
def Graph.searchFrom [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t)
    (best: t) (popped: Option ((Nat, v), Set (Nat, v))):
    t
    decreasing (
      Graph.unfoundIn costs graph.vertices best,
      Graph.totalCost costs graph.vertices best,
      Graph.poppedSize popped
    )
:=
  match popped with
    | None => best
    | Some ((cost, vertex), rest) =>
      if Graph.isBest costs best vertex cost then
        let relaxed := Graph.relaxEdges costs cost (graph.edges vertex) rest best
        Graph.searchFrom graph costs relaxed.snd relaxed.fst.popMin
          [decreasing := Graph.expandSmaller graph costs cost vertex rest best]
      else
        Graph.searchFrom graph costs best rest.popMin
          [decreasing := Nat.LexLess3.Third byComputing byComputing (arithmetic [Graph.poppedSizeAtMost rest])]

--| Dijkstra's search with its costs in a table of `costs`: the table of
--| least costs it finds, from the sources, each given with the cost of
--| starting there. `Graph.distances` is this at [`Graph.mapCosts`].
def Graph.distancesWith [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat)): t :=
  let start := Graph.relaxEdges costs 0 sources Set.empty costs.empty
  graph.searchFrom costs start.snd start.fst.popMin

-- Searching by number

-- When every vertex the search can meet has a number, it runs on the numbers
-- alone: the queue holds (cost, number) pairs, which compare as numbers
-- whatever the vertices are, and the costs are one array of numbers. It is
-- proved by being, step for step, the search above on the graph of the
-- numbers, `Graph.renumbered`.

--| Whether every listed vertex and every source has a number.
def Graph.allNumbered (graph: Graph v) (numbering: Numbering v) (sources: List (v, Nat)): Bool :=
  sources.all (source => (numbering.number source.fst).isSome)
    && graph.vertices.all (vertex => (numbering.number vertex).isSome)

--| The edges out of the vertex numbered `i`.
def Graph.edgesAt (graph: Graph v) (numbering: Numbering v) (i: Nat): List (v, Nat) := match numbering.decode i with
  | None => []
  | Some vertex => graph.edges vertex

--| Edges to numbered vertices, as edges to their numbers.
def Numbering.renumber (numbering: Numbering v) (edges: List (v, Nat)): List (Nat, Nat) :=
  edges.filterMap ((next, weight) => numbering.number next |> .map (i => (i, weight)))

--| An edge to a number is an edge to the vertex with that number.
theorem Numbering.memRenumber ∀ (numbering: Numbering v) (edges: List (v, Nat)) (i weight: Nat):
    ((i, weight) ∈ numbering.renumber edges)
      ↔ (∃ (next: v) => ((next, weight) ∈ edges) ∧ (numbering.number next = Some i)) :=
  let step: (v, Nat) → Option (Nat, Nat) := (next, weight) => numbering.number next |> .map (i => (i, weight))
  {
    forward = member =>
      let (Witness (next, cost) (Both edge same)) := (List.memFilterMap step (i, weight) edges).forward member
      match numbered: numbering.number next with
        | Some j =>
          let pair: (j, cost) = (i, weight) := Option.someInjective same
          Witness next
            (Both (rewrite <- Eq.cong Pair.snd pair then edge) (rewrite <- Eq.cong Pair.fst pair then numbered)),
    backward = (Witness next (Both edge numbered)) =>
      (List.memFilterMap step (i, weight) edges).backward (Witness (next, weight) (Both edge (rewrite numbered)))
  }

--| The graph with each numbered vertex's number in its place.
def Graph.renumbered (graph: Graph v) (numbering: Numbering v): Graph Nat := {
  edges = i => numbering.renumber (graph.edgesAt numbering i),
  vertices = graph.vertices.filterMap numbering.number,
  listed = i j weight edge =>
    let (Witness next (Both from numbered)) := (numbering.memRenumber (graph.edgesAt numbering i) j weight).forward edge
    match numbering.decode i with
      | Some vertex =>
        List.memFilterMapIntro numbering.number next j graph.vertices (graph.listed vertex next weight from) numbered
}

--| Costs by number, for the proofs about the search by number: cells for the
--| numbers below a size, as in [`Numbering.Table`], and a map for the rest,
--| which that search never meets. With the map the laws of
--| [`Graph.Costs`] hold at every number.
type Graph.Cells = { cells: Array Nat, beyond: Map Nat Nat }

--| The cells alone.
def Graph.Cells.of (cells: Array Nat): Graph.Cells := { cells, beyond = Map.empty }

def Graph.Cells.get (table: Graph.Cells) (i: Nat): Option Nat :=
  if i < table.cells.size then Numbering.Table.cellCost (table.cells.getOr i 0) else table.beyond.get i

def Graph.Cells.set (table: Graph.Cells) (i cost: Nat): Graph.Cells := match table with
  | { cells, beyond } =>
    if i < cells.size then { cells = cells.set i (cost + 1), beyond } else { cells, beyond = beyond.insert i cost }

--| With no costs beyond them, the cells are all there is to read.
theorem Graph.Cells.getOf ∀ (cells: Array Nat) (i: Nat):
    (Graph.Cells.of cells).get i = Numbering.Table.cellCost (cells.getOr i 0) :=
  if inside: i < cells.size then rewrite inside
  else rewrite Bool.falseOfNotTrue _ inside, List.getOrPast cells.toList i 0 (Nat.leOfNotLt i cells.size inside)

--| Setting a cell in range changes only the cells.
theorem Graph.Cells.setOf ∀ (cells: Array Nat) (i cost: Nat)
    (inside: i < cells.size):
    (Graph.Cells.of cells).set i cost = Graph.Cells.of (cells.set i (cost + 1)) :=
  rewrite inside

--| A number has the cost it was last set to.
theorem Graph.Cells.getSet ∀ (table: Graph.Cells) (i cost: Nat): (table.set i cost).get i = Some cost :=
  if inside: i < table.cells.size then
    rewrite inside, Array.sizeSet table.cells i (cost + 1), inside, Array.getOrSet table.cells i (cost + 1) 0 inside
  else rewrite Bool.falseOfNotTrue _ inside, Bool.falseOfNotTrue _ inside then Map.getInsert i cost table.beyond

--| Setting one number's cost leaves every other number's as it was.
theorem Graph.Cells.getSetOther ∀ (table: Graph.Cells) (i cost j: Nat)
    (apart: j ≠ i):
    (table.set i cost).get j = table.get j :=
  if inside: i < table.cells.size then
    rewrite inside, Array.sizeSet table.cells i (cost + 1), Array.getOrSetOther table.cells i (cost + 1) j 0 apart
  else rewrite Bool.falseOfNotTrue _ inside, Map.getInsertOther i cost j apart table.beyond

--| Costs by number, with `size` cells.
def Graph.cellCosts (size: Nat): Graph.Costs Nat Graph.Cells := {
  empty = Graph.Cells.of (Array.replicate size 0),
  get = table i => table.get i,
  set = table i cost => table.set i cost,
  getEmpty = i => (rewrite Graph.Cells.getOf (Array.replicate size 0) i, Array.getOrReplicate size 0 i),
  getSet = table i cost => Graph.Cells.getSet table i cost,
  getSetOther = table i cost j apart => Graph.Cells.getSetOther table i cost j apart
}

--| Whether `total` is less than the cost in `cell`, or it has none.
def Numbering.Table.cellImproves (cell total: Nat): Bool := match cell with
  | Zero => True
  | Succ known => total < known

--| Whether the cost in `cell` is `cost`.
def Numbering.Table.cellIs (cell cost: Nat): Bool := match cell with
  | Zero => False
  | Succ known => known == cost

--| [`Graph.relaxEdges`] by number: `cells` has the least cost found for each
--| number, as [`Numbering.Table.cellCost`] reads it.
@[tailrec]
def Graph.relaxCells (numbering: Numbering v) (cost: Nat):
    (edges: List (v, Nat)) → (queue: Set (Nat, Nat)) → (cells: Array Nat) → (Set (Nat, Nat), Array Nat)
  | [], queue, cells => (queue, cells)
  | [(next, weight), ..rest], queue, cells =>
    match numbering.number next with
      | None => Graph.relaxCells numbering cost rest queue cells
      | Some i =>
        if Numbering.Table.cellImproves (cells.getOr i 0) (cost + weight) then
          Graph.relaxCells numbering cost rest (queue.insert (cost + weight, i)) (cells.set i (cost + weight + 1))
        else Graph.relaxCells numbering cost rest queue cells

--| Relaxing edges keeps the number of cells.
theorem Graph.relaxCellsSize ∀ (numbering: Numbering v) (cost: Nat) (edges: List (v, Nat))
    (queue: Set (Nat, Nat)) (cells: Array Nat):
    (Graph.relaxCells numbering cost edges queue cells).snd.size = cells.size :=
  match edges with
    | [] => byComputing
    | [(next, weight), ..rest] =>
      match numbered: numbering.number next with
        | None => Graph.relaxCellsSize numbering cost rest queue cells
        | Some i =>
          match better: Numbering.Table.cellImproves (cells.getOr i 0) (cost + weight) with
            | False => Graph.relaxCellsSize numbering cost rest queue cells
            | True =>
              Eq.trans
                (Graph.relaxCellsSize numbering cost rest
                  (queue.insert (cost + weight, i))
                  (cells.set i (cost + weight + 1)))
                (Array.sizeSet cells i (cost + weight + 1))

--| Relaxing edges by number is relaxing the renumbered edges.
theorem Graph.relaxCellsIs ∀ (numbering: Numbering v) (cost: Nat) (edges: List (v, Nat))
    (queue: Set (Nat, Nat)) (cells: Array Nat)
    (sized: cells.size = numbering.size):
    Graph.relaxEdges (Graph.cellCosts numbering.size) cost (numbering.renumber edges) queue (Graph.Cells.of cells)
      = (
        (Graph.relaxCells numbering cost edges queue cells).fst,
        Graph.Cells.of (Graph.relaxCells numbering cost edges queue cells).snd
      ) :=
  match edges with
    | [] => byComputing
    | [(next, weight), ..rest] =>
      match numbered: numbering.number next with
        | None => Graph.relaxCellsIs numbering cost rest queue cells sized
        | Some i =>
          let inside: i < cells.size := rewrite sized then numbering.below next i numbered
          let improvesIs: Graph.improves (Graph.cellCosts numbering.size) (Graph.Cells.of cells) i (cost + weight)
            = Numbering.Table.cellImproves (cells.getOr i 0) (cost + weight) :=
            rewrite Graph.Cells.getOf cells i then
              match cells.getOr i 0 with
                | Zero => byComputing
                | Succ known => byComputing
          match better: Numbering.Table.cellImproves (cells.getOr i 0) (cost + weight) with
            | False => rewrite improvesIs then Graph.relaxCellsIs numbering cost rest queue cells sized
            | True =>
              rewrite improvesIs, Graph.Cells.setOf cells i (cost + weight) inside then
                Graph.relaxCellsIs numbering cost rest
                  (queue.insert (cost + weight, i))
                  (cells.set i (cost + weight + 1))
                  (rewrite Array.sizeSet cells i (cost + weight + 1) then sized)

--| [`Graph.expandSmaller`] by number.
theorem Graph.expandCellsSmaller ∀ (graph: Graph v) (numbering: Numbering v) (cost i: Nat)
    (rest: Set (Nat, Nat)) (cells: Array Nat)
    (sized: cells.size = numbering.size):
    Nat.LexLess3
      (Graph.unfoundIn
        (Graph.cellCosts numbering.size)
        (graph.renumbered numbering).vertices
        (Graph.Cells.of (Graph.relaxCells numbering cost (graph.edgesAt numbering i) rest cells).snd))
      (Graph.totalCost
        (Graph.cellCosts numbering.size)
        (graph.renumbered numbering).vertices
        (Graph.Cells.of (Graph.relaxCells numbering cost (graph.edgesAt numbering i) rest cells).snd))
      (Graph.poppedSize (Graph.relaxCells numbering cost (graph.edgesAt numbering i) rest cells).fst.popMin)
      (Graph.unfoundIn (Graph.cellCosts numbering.size) (graph.renumbered numbering).vertices (Graph.Cells.of cells))
      (Graph.totalCost (Graph.cellCosts numbering.size) (graph.renumbered numbering).vertices (Graph.Cells.of cells))
      (rest.size + 1) :=
  let smaller :=
    Graph.expandSmaller (graph.renumbered numbering) (Graph.cellCosts numbering.size) cost i rest (Graph.Cells.of cells)
  let relaxedIs: Graph.relaxEdges
    (Graph.cellCosts numbering.size)
    cost
    ((graph.renumbered numbering).edges i)
    rest
    (Graph.Cells.of cells)
    = (
      (Graph.relaxCells numbering cost (graph.edgesAt numbering i) rest cells).fst,
      Graph.Cells.of (Graph.relaxCells numbering cost (graph.edgesAt numbering i) rest cells).snd
    ) :=
    Graph.relaxCellsIs numbering cost (graph.edgesAt numbering i) rest cells sized
  rewrite relaxedIs at smaller then smaller

--| [`Graph.searchFrom`] by number: `cells` has the least cost found so far
--| for each number, and `popped` is the least (cost, number) pair still to
--| look at with the rest of the queue.
@[tailrec]
def Graph.searchCells (graph: Graph v) (numbering: Numbering v)
    (cells: Array Nat) (popped: Option ((Nat, Nat), Set (Nat, Nat)))
    (sized: cells.size = numbering.size):
    Array Nat
    decreasing (
      Graph.unfoundIn (Graph.cellCosts numbering.size) (graph.renumbered numbering).vertices (Graph.Cells.of cells),
      Graph.totalCost (Graph.cellCosts numbering.size) (graph.renumbered numbering).vertices (Graph.Cells.of cells),
      Graph.poppedSize popped
    )
:=
  match popped with
    | None => cells
    | Some ((cost, i), rest) =>
      if Numbering.Table.cellIs (cells.getOr i 0) cost then
        match relaxed: Graph.relaxCells numbering cost (graph.edgesAt numbering i) rest cells with
          | (queue, more) =>
            Graph.searchCells graph numbering more queue.popMin
              (
                let kept := Graph.relaxCellsSize numbering cost (graph.edgesAt numbering i) rest cells
                rewrite relaxed at kept then Eq.trans kept sized)
              [decreasing := (
                let smaller := Graph.expandCellsSmaller graph numbering cost i rest cells sized
                rewrite relaxed at smaller then smaller)]
      else
        Graph.searchCells graph numbering cells rest.popMin sized
          [decreasing := Nat.LexLess3.Third byComputing byComputing (arithmetic [Graph.poppedSizeAtMost rest])]

--| Searching by number is searching the renumbered graph.
theorem Graph.searchCellsIs ∀ (graph: Graph v) (numbering: Numbering v)
    (cells: Array Nat) (popped: Option ((Nat, Nat), Set (Nat, Nat)))
    (sized: cells.size = numbering.size):
    (graph.renumbered numbering).searchFrom (Graph.cellCosts numbering.size) (Graph.Cells.of cells) popped
      = Graph.Cells.of (graph.searchCells numbering cells popped sized)
    decreasing (
      Graph.unfoundIn (Graph.cellCosts numbering.size) (graph.renumbered numbering).vertices (Graph.Cells.of cells),
      Graph.totalCost (Graph.cellCosts numbering.size) (graph.renumbered numbering).vertices (Graph.Cells.of cells),
      Graph.poppedSize popped
    )
:=
  let costs := Graph.cellCosts numbering.size
  let numbers := graph.renumbered numbering
  match popped with
    | None =>
      rewrite Graph.searchFrom.eq1 numbers costs (Graph.Cells.of cells),
          Graph.searchCells.eq1 graph numbering cells sized
    | Some ((cost, i), rest) =>
      let isBestIs: Graph.isBest costs (Graph.Cells.of cells) i cost = Numbering.Table.cellIs (cells.getOr i 0) cost :=
        rewrite Graph.Cells.getOf cells i then
          match cells.getOr i 0 with
            | Zero => byComputing
            | Succ known => byComputing
      match current: Numbering.Table.cellIs (cells.getOr i 0) cost with
        | False =>
          rewrite Graph.searchFrom.eq2.ifFalse numbers costs
                (Graph.Cells.of cells)
                cost
                i
                rest
                (Eq.trans isBestIs current),
              Graph.searchCells.eq2 graph numbering cells sized cost i rest,
              current then
            Graph.searchCellsIs graph numbering cells rest.popMin sized
              [decreasing := Nat.LexLess3.Third byComputing byComputing (arithmetic [Graph.poppedSizeAtMost rest])]
        | True =>
          let relaxed := Graph.relaxCells numbering cost (graph.edgesAt numbering i) rest cells
          let relaxedIs: Graph.relaxEdges costs cost (numbers.edges i) rest (Graph.Cells.of cells)
            = (relaxed.fst, Graph.Cells.of relaxed.snd) :=
            Graph.relaxCellsIs numbering cost (graph.edgesAt numbering i) rest cells sized
          rewrite Graph.searchFrom.eq2.ifTrue numbers costs
                (Graph.Cells.of cells)
                cost
                i
                rest
                (Eq.trans isBestIs current),
              Graph.searchCells.eq2 graph numbering cells sized cost i rest,
              current,
              relaxedIs then
            Graph.searchCellsIs graph numbering relaxed.snd relaxed.fst.popMin
              (Eq.trans (Graph.relaxCellsSize numbering cost (graph.edgesAt numbering i) rest cells) sized)
              [decreasing := Graph.expandCellsSmaller graph numbering cost i rest cells sized]

--| Searching keeps the number of cells.
theorem Graph.searchCellsSize ∀ (graph: Graph v) (numbering: Numbering v)
    (cells: Array Nat) (popped: Option ((Nat, Nat), Set (Nat, Nat)))
    (sized: cells.size = numbering.size):
    (graph.searchCells numbering cells popped sized).size = numbering.size
    decreasing (
      Graph.unfoundIn (Graph.cellCosts numbering.size) (graph.renumbered numbering).vertices (Graph.Cells.of cells),
      Graph.totalCost (Graph.cellCosts numbering.size) (graph.renumbered numbering).vertices (Graph.Cells.of cells),
      Graph.poppedSize popped
    )
:=
  match popped with
    | None => rewrite Graph.searchCells.eq1 graph numbering cells sized then sized
    | Some ((cost, i), rest) =>
      match current: Numbering.Table.cellIs (cells.getOr i 0) cost with
        | False =>
          rewrite Graph.searchCells.eq2 graph numbering cells sized cost i rest, current then
            Graph.searchCellsSize graph numbering cells rest.popMin sized
              [decreasing := Nat.LexLess3.Third byComputing byComputing (arithmetic [Graph.poppedSizeAtMost rest])]
        | True =>
          let relaxed := Graph.relaxCells numbering cost (graph.edgesAt numbering i) rest cells
          rewrite Graph.searchCells.eq2 graph numbering cells sized cost i rest, current then
            Graph.searchCellsSize graph numbering relaxed.snd relaxed.fst.popMin
              (Eq.trans (Graph.relaxCellsSize numbering cost (graph.edgesAt numbering i) rest cells) sized)
              [decreasing := Graph.expandCellsSmaller graph numbering cost i rest cells sized]

--| Dijkstra's search by number: the least cost found for each number, as
--| [`Numbering.Table.cellCost`] reads it.
def Graph.distanceCells (graph: Graph v) (numbering: Numbering v) (sources: List (v, Nat)): Array Nat :=
  let start := Graph.relaxCells numbering 0 sources Set.empty (Array.replicate numbering.size 0)
  graph.searchCells numbering start.snd start.fst.popMin
    (Eq.trans
      (Graph.relaxCellsSize numbering 0 sources Set.empty (Array.replicate numbering.size 0))
      (Array.sizeReplicate numbering.size 0))

--| There is a cell for every number.
theorem Graph.distanceCellsSize ∀ (graph: Graph v) (numbering: Numbering v) (sources: List (v, Nat)):
    (graph.distanceCells numbering sources).size = numbering.size :=
  let start := Graph.relaxCells numbering 0 sources Set.empty (Array.replicate numbering.size 0)
  Graph.searchCellsSize graph numbering start.snd start.fst.popMin
    (Eq.trans
      (Graph.relaxCellsSize numbering 0 sources Set.empty (Array.replicate numbering.size 0))
      (Array.sizeReplicate numbering.size 0))

--| Its costs are those of the search of the renumbered graph.
theorem Graph.distanceCellsIs ∀ (graph: Graph v) (numbering: Numbering v) (sources: List (v, Nat)):
    (graph.renumbered numbering).distancesWith (Graph.cellCosts numbering.size) (numbering.renumber sources)
      = Graph.Cells.of (graph.distanceCells numbering sources) :=
  let blank := Array.replicate numbering.size 0
  let start := Graph.relaxCells numbering 0 sources Set.empty blank
  let startIs: Graph.relaxEdges
    (Graph.cellCosts numbering.size)
    0
    (numbering.renumber sources)
    Set.empty
    (Graph.cellCosts numbering.size).empty
    = (start.fst, Graph.Cells.of start.snd) :=
    Graph.relaxCellsIs numbering 0 sources Set.empty blank (Array.sizeReplicate numbering.size 0)
  rewrite startIs then
    Graph.searchCellsIs graph numbering start.snd start.fst.popMin
      (Eq.trans (Graph.relaxCellsSize numbering 0 sources Set.empty blank) (Array.sizeReplicate numbering.size 0))

--| The least cost to each vertex reachable from one of the sources, each
--| given with the cost of starting there. With a `numbering` that numbers the
--| vertices densely, such as a grid's positions row by row, the search keeps
--| the numbered vertices' costs in an array rather than a map, which is faster;
--| [`Graph.distancesCorrect`] and [`Graph.distancesShortest`] hold for any
--| numbering, so the costs are the same. Without one (a numbering of size 0) every
--| cost is kept in a map.
def Graph.distances [auto ord: Ord v] (graph: Graph v)
    (numbering: Numbering v := Numbering.none) (sources: List (v, Nat)):
    Map v Nat :=
  -- Kept small enough for the optimiser to inline at each call, so that
  -- the map branch's `Ord` is the caller's own instance and the tree's
  -- lookups are specialised to it, as they were before there was an numbering
  -- (6% of day 15's instructions otherwise). So the indexed branch is a
  -- call, of a definition too large to inline.
  match numbering.size with
    | Zero => graph.distancesWith Graph.mapCosts sources
    | Succ _ => graph.distancesByNumbering numbering sources

--| `Graph.distances` with the costs of the vertices `numbering` numbers in an
--| array: the search by number, unless it could meet a vertex without one.
--| Then the search keeps vertices on its queue, and the table's map holds the
--| costs of those without a number.
def Graph.distancesByNumbering [auto ord: Ord v] (graph: Graph v) (numbering: Numbering v) (sources: List (v, Nat)):
    Map v Nat :=
  if graph.allNumbered numbering sources then numbering.cellsToMap (graph.distanceCells numbering sources)
  else Numbering.Table.toMap numbering (graph.distancesWith (Graph.numberedCosts numbering) sources)

--| What holds at each step of the search.
--| Every queued pair and every cost in `best` is reached; `best` has each
--| source for no more than its starting cost; and each vertex in `best` is
--| either queued at the cost it has there, or done: `best` has each of its
--| edges' vertices for no more than the two costs together. That the queue
--| gives its least pair first is not needed: it is why few pairs are looked
--| at twice, not why the costs are the least.
def Graph.SearchState [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (reach: v → Nat → Prop) (queue: Set (Nat, v)) (best: t):
    Prop :=
  (∀ (cost: Nat) (vertex: v) => (cost, vertex) ∈ queue → reach vertex cost)
    ∧ ((∀ (vertex: v) (cost: Nat) => costs.get best vertex = Some cost → reach vertex cost)
      ∧ ((∀ (source: v) (start: Nat) => (source, start) ∈ sources → Graph.BoundBy (costs.get best) start source)
        ∧ (∀ (vertex: v) (cost: Nat) => costs.get best vertex = Some cost
          → ((cost, vertex) ∈ queue)
            ∨ (∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex
              → Graph.BoundBy (costs.get best) (cost + weight) next))))

--| Relaxing edges keeps every bound `best` gives.
theorem Graph.relaxBound ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (cost: Nat) (edges: List (v, Nat))
    (queue: Set (Nat, v)) (best: t) (bound: Nat) (vertex: v)
    (before: Graph.BoundBy (costs.get best) bound vertex):
    Graph.BoundBy (costs.get (Graph.relaxEdges costs cost edges queue best).snd) bound vertex :=
  let (Witness known (Both got le)) := before
  Graph.boundByWeaken _ known bound vertex (Graph.relaxLowers costs cost edges queue best vertex known got) le

--| Dropping a popped pair whose cost is not its vertex's in `best` keeps the
--| search state.
theorem Graph.skipKeeps ∀ [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (reach: v → Nat → Prop) (queue: Set (Nat, v)) (best: t) (cost: Nat) (vertex: v)
    (stale: Graph.isBest costs best vertex cost = False)
    (invariant: Graph.SearchState graph costs sources reach queue best):
    Graph.SearchState graph costs sources reach (queue.remove (cost, vertex)) best :=
  let (Both queuedReach (Both bestReach (Both sourcesBound accounted))) := invariant
  Both
    (other otherVertex there =>
      queuedReach other otherVertex (Set.containsOfRemove queue (cost, vertex) (other, otherVertex) there))
    (Both bestReach
      (Both sourcesBound (other otherCost got =>
        match accounted other otherCost got with
          | Inr closed => Inr closed
          | Inl queued =>
            if same: (otherCost, other) = (cost, vertex) then
              let current: Graph.isBest costs best vertex cost = True :=
                rewrite <- Eq.cong Pair.fst same, <- Eq.cong Pair.snd same, got then DecEq.refl otherCost
              Void.impossible (Bool.falseNotTrue (Eq.trans stale.flipped current))
            else Inl (Eq.trans (Set.containsRemoveOther queue (cost, vertex) (otherCost, other) same) queued))))

--| Relaxing the popped vertex's edges keeps the search state.
theorem Graph.expandKeeps ∀ [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (reach: v → Nat → Prop)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight))
    (queue: Set (Nat, v)) (best: t) (cost: Nat) (vertex: v)
    (found: queue.min = Some (cost, vertex))
    (invariant: Graph.SearchState graph costs sources reach queue best):
    Graph.SearchState graph costs sources reach
      (Graph.relaxEdges costs cost (graph.edges vertex) (queue.remove (cost, vertex)) best).fst
      (Graph.relaxEdges costs cost (graph.edges vertex) (queue.remove (cost, vertex)) best).snd :=
  let (Both queuedReach (Both bestReach (Both sourcesBound accounted))) := invariant
  let rest := queue.remove (cost, vertex)
  let edges := graph.edges vertex
  let relaxed := Graph.relaxEdges costs cost edges rest best
  let reached := queuedReach cost vertex (Set.containsMin queue (cost, vertex) found)
  let relaxedReach: ∀ (other: Nat) (otherVertex: v) => (other, otherVertex) ∈ relaxed.fst → reach otherVertex other :=
    other otherVertex there =>
      match Graph.relaxAdded costs cost edges rest best other otherVertex there with
        | Inl inRest =>
          queuedReach other otherVertex (Set.containsOfRemove queue (cost, vertex) (other, otherVertex) inRest)
        | Inr (Witness weight (Both edge costsEqual)) =>
          rewrite costsEqual then edgesReach vertex cost reached otherVertex weight edge
  Both relaxedReach
    (Both
      (other otherCost got =>
        match Graph.relaxBest costs cost edges rest best other otherCost got with
          | Inl old => bestReach other otherCost old
          | Inr queued => relaxedReach otherCost other queued)
      (Both
        (source start member =>
          Graph.relaxBound costs cost edges rest best start source (sourcesBound source start member))
        (other otherCost got =>
          match Graph.relaxBest costs cost edges rest best other otherCost got with
            | Inr queued => Inl queued
            | Inl old =>
              match accounted other otherCost old with
                | Inr closed => Inr (to weight edge =>
                  Graph.relaxBound costs cost edges rest best (otherCost + weight) to (closed to weight edge))
                | Inl queued =>
                  if same: (otherCost, other) = (cost, vertex) then
                    Inr (to weight edge =>
                      rewrite Eq.cong Pair.fst same then
                        Graph.relaxCovers costs cost edges rest best to weight
                          (rewrite <- Eq.cong Pair.snd same then edge))
                  else
                    Inl
                      (Graph.relaxKeeps costs cost edges rest best
                        (otherCost, other)
                        (Eq.trans (Set.containsRemoveOther queue (cost, vertex) (otherCost, other) same) queued)))))

--| The search returns what `SearchResultBy` says, from any search state.
theorem Graph.searchFromCorrect ∀ [auto ord: Ord v] (graph: Graph v) (costs: Graph.Costs v t) (sources: List (v, Nat))
    (reach: v → Nat → Prop)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight))
    (queue: Set (Nat, v)) (best: t) (popped: Option ((Nat, v), Set (Nat, v)))
    (found: queue.popMin = popped)
    (invariant: Graph.SearchState graph costs sources reach queue best):
    Graph.SearchResultBy graph sources reach (costs.get (graph.searchFrom costs best popped))
    decreasing (
      Graph.unfoundIn costs graph.vertices best,
      Graph.totalCost costs graph.vertices best,
      Graph.poppedSize popped
    )
:=
  match popped with
    | None =>
      rewrite Graph.searchFrom.eq1 graph costs best then
        let (Both _ (Both bestReach (Both sourcesBound accounted))) := invariant
        Both bestReach
          (Both sourcesBound (vertex cost got =>
            match accounted vertex cost got with
              | Inr closed => closed
              | Inl queued =>
                Void.impossible
                  (Bool.falseNotTrue
                    (Eq.trans
                      (Eq.flipped (Set.missingOfMinNone queue (Set.popMinNone queue found) (cost, vertex)))
                      queued))))
    | Some ((cost, vertex), rest) =>
      let (Both least restIs) := Set.popMinSome queue (cost, vertex) rest found
      match current: Graph.isBest costs best vertex cost with
        | False =>
          rewrite Graph.searchFrom.eq2.ifFalse graph costs best cost vertex rest current then
            Graph.searchFromCorrect graph costs sources reach edgesReach rest best rest.popMin byComputing
              (rewrite restIs then Graph.skipKeeps graph costs sources reach queue best cost vertex current invariant)
              [decreasing := Nat.LexLess3.Third byComputing byComputing (arithmetic [Graph.poppedSizeAtMost rest])]
        | True =>
          let relaxed := Graph.relaxEdges costs cost (graph.edges vertex) rest best
          rewrite Graph.searchFrom.eq2.ifTrue graph costs best cost vertex rest current then
            Graph.searchFromCorrect graph costs sources reach edgesReach relaxed.fst relaxed.snd relaxed.fst.popMin
                byComputing
                (rewrite restIs then
                  Graph.expandKeeps graph costs sources reach edgesReach queue best cost vertex least invariant)
                [decreasing := Graph.expandSmaller graph costs cost vertex rest best]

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
  let startQueued: ∀ (vertex: v) (cost: Nat) => costs.get start.snd vertex = Some cost → (cost, vertex) ∈ start.fst :=
    vertex cost got =>
      match Graph.relaxBest costs 0 sources Set.empty costs.empty vertex cost got with
        | Inl none => (Option.noneNotSome cost (Eq.trans (costs.getEmpty vertex).flipped none)).impossible
        | Inr queued => queued
  let startReach: ∀ (cost: Nat) (vertex: v) => (cost, vertex) ∈ start.fst → reach vertex cost := cost vertex there =>
    match Graph.relaxAdded costs 0 sources Set.empty costs.empty cost vertex there with
      | Inl none => cases
      | Inr (Witness begin (Both member costsEqual)) =>
        let same: cost = begin := arithmetic
        rewrite same then sourcesReach vertex begin member
  let initial: Graph.SearchState graph costs sources reach start.fst start.snd :=
    Both startReach
      (Both
        (vertex cost got => startReach cost vertex (startQueued vertex cost got))
        (Both
          (source begin member =>
            Graph.boundByWeaken _
              (0 + begin)
              begin
              source
              (Graph.relaxCovers costs 0 sources Set.empty costs.empty source begin member)
              (arithmetic))
          (vertex cost got => Inl (startQueued vertex cost got))))
  Graph.searchFromCorrect graph costs sources reach edgesReach start.fst start.snd start.fst.popMin byComputing initial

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

--| The search by number returns what `SearchResult` says, when no vertex it
--| can meet is without a number.
theorem Graph.distanceCellsCorrect ∀ [auto ord: Ord v] (graph: Graph v) (numbering: Numbering v)
    (sources: List (v, Nat)) (reach: v → Nat → Prop)
    (sourcesReach: ∀ (source: v) (start: Nat) => (source, start) ∈ sources → reach source start)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight))
    (numbered: graph.allNumbered numbering sources = True):
    Graph.SearchResult graph sources reach (numbering.cellsToMap (graph.distanceCells numbering sources)) :=
  let numbers := graph.renumbered numbering
  let cells := graph.distanceCells numbering sources
  let result := numbering.cellsToMap cells
  let (Both sourcesNumbered verticesNumbered) := numbered
  -- A number is reached as its vertex is.
  let reachNumber: Nat → Nat → Prop := i cost => ∃ (vertex: v) => (numbering.number vertex = Some i) ∧ reach vertex cost
  let edgesFrom: ∀ (vertex: v) (i: Nat) => numbering.number vertex = Some i
    → graph.edgesAt numbering i = graph.edges vertex :=
    vertex i own => rewrite numbering.roundTrip vertex i own
  let correct :=
    Graph.distancesWithCorrect numbers
      (Graph.cellCosts numbering.size)
      (numbering.renumber sources)
      reachNumber
      (i start member =>
        let (Witness source (Both inSources own)) := (numbering.memRenumber sources i start).forward member
        Witness source (Both own (sourcesReach source start inSources)))
      (i cost reached j weight member =>
        let (Witness vertex (Both own reachedVertex)) := reached
        let (Witness next (Both edge atNext)) :=
          (numbering.memRenumber (graph.edgesAt numbering i) j weight).forward member
        Witness next
          (Both atNext
            (edgesReach vertex cost reachedVertex next weight (rewrite edgesFrom vertex i own at edge then edge))))
  rewrite graph.distanceCellsIs numbering sources at correct then
    let (Both reached (Both sourcesBound closed)) := correct
    let sized := graph.distanceCellsSize numbering sources
    let got := vertex cost => numbering.getCellsToMap cells sized vertex cost
    -- A bound on a vertex's number is a bound on the vertex.
    let bound: ∀ (vertex: v) (i cost: Nat) => numbering.number vertex = Some i
      → Graph.BoundBy ((Graph.cellCosts numbering.size).get (Graph.Cells.of cells)) cost i
      → Graph.Bound result cost vertex :=
      vertex i cost own (Witness found (Both there le)) =>
        Witness found
          (Both
            ((got vertex found).backward (Witness i (Both own (Eq.trans (Graph.Cells.getOf cells i).flipped there))))
            le)
    Both
      (vertex cost there =>
        let (Witness i (Both own cell)) := (got vertex cost).forward there
        let (Witness other (Both atOther reachedOther)) := reached i cost (Eq.trans (Graph.Cells.getOf cells i) cell)
        rewrite numbering.distinct own atOther then reachedOther)
      (Both
        (source start member =>
          let (Witness i own) :=
            (Option.isSomeReads (numbering.number source)).forward
              (List.allMember
                (source => (numbering.number source.fst).isSome)
                sources
                sourcesNumbered
                (source, start)
                member)
          bound source i start own
            (sourcesBound i start
              ((numbering.memRenumber sources i start).backward (Witness source (Both member own)))))
        (vertex cost there next weight edge =>
          let (Witness i (Both own cell)) := (got vertex cost).forward there
          let (Witness j atNext) :=
            (Option.isSomeReads (numbering.number next)).forward
              (List.allMember
                (vertex => (numbering.number vertex).isSome)
                graph.vertices
                verticesNumbered
                next
                (graph.listed vertex next weight edge))
          bound next j
            (cost + weight)
            atNext
            (closed i cost
              (Eq.trans (Graph.Cells.getOf cells i) cell)
              j
              weight
              ((numbering.memRenumber (graph.edgesAt numbering i) j weight).backward
                (Witness next (Both (rewrite edgesFrom vertex i own then edge) atNext))))))

--| Dijkstra's search returns what `SearchResult` says, for any `reach` that
--| holds at each source for its starting cost and along each edge, with
--| any `numbering`.
theorem Graph.distancesCorrect ∀ [auto ord: Ord v] (graph: Graph v) (numbering: Numbering v := Numbering.none)
    (sources: List (v, Nat)) (reach: v → Nat → Prop)
    (sourcesReach: ∀ (source: v) (start: Nat) => (source, start) ∈ sources → reach source start)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight)):
    Graph.SearchResult graph sources reach (graph.distances (numbering := numbering) sources) :=
  match empty: numbering.size with
    | Zero => Graph.distancesWithCorrect graph Graph.mapCosts sources reach sourcesReach edgesReach
    | Succ _ =>
      match numbered: graph.allNumbered numbering sources with
        | True => Graph.distanceCellsCorrect graph numbering sources reach sourcesReach edgesReach numbered
        | False =>
          let table := graph.distancesWith (Graph.numberedCosts numbering) sources
          Graph.searchResultBySame graph sources reach
            ((Graph.numberedCosts numbering).get table)
            (vertex => (Numbering.Table.toMap numbering table).get vertex)
            (vertex => Numbering.Table.getToMap numbering table vertex)
            (Graph.distancesWithCorrect graph (Graph.numberedCosts numbering) sources reach sourcesReach edgesReach)

--| Each cost Dijkstra's search finds is a walk's from a source, and no walk
--| from a source costs less, with any `numbering`.
theorem Graph.distancesShortest ∀ [auto ord: Ord v] (graph: Graph v)
    (numbering: Numbering v := Numbering.none) (sources: List (v, Nat)):
    Graph.Shortest graph sources (graph.distances (numbering := numbering) sources) :=
  Graph.shortestOfResult graph sources
    (graph.distances (numbering := numbering) sources)
    (Graph.distancesCorrect graph
      (numbering := numbering)
      sources
      (graph.Reached sources)
      (Graph.reachedSources graph sources)
      (Graph.reachedEdges graph sources))

-- One graph searched with its costs in a map, by number, and with 5 left
-- without a number, all giving `costs`.
def Graph.distancesAgree (graph: Graph Nat) (sources costs: List (Nat, Nat)): Bool :=
  graph.distances sources |> .toList |> (found => found == costs)
    ∧ (graph.distances (numbering := Numbering.ofList (0 ..< 6)) sources).toList == costs
    ∧ (graph.distances (numbering := Numbering.ofList (0 ..< 5)) sources).toList == costs

test "Graph.distances leaves out an unreachable vertex" :=
  let graph: Graph Nat :=
    Graph.fromEdges
      (match
        | 0 => [(1, 4)]
        | 2 => [(1, 1)]
        | _ => [])
      (0 ..< 6)
  Graph.distancesAgree graph [(0, 0)] [(0, 0), (1, 4)]

test "Graph.distances with edges that cost 0" :=
  let graph: Graph Nat :=
    Graph.fromEdges
      (match
        | 0 => [(1, 0)]
        | 1 => [(0, 0), (5, 0)]
        | 5 => [(5, 0), (2, 3)]
        | _ => [])
      (0 ..< 6)
  Graph.distancesAgree graph [(0, 0)] [(0, 0), (1, 0), (2, 3), (5, 0)]

test "Graph.distances from a source with no edges, and from none" :=
  let graph: Graph Nat :=
    Graph.fromEdges
      (match
        | 0 => [(1, 1)]
        | _ => [])
      (0 ..< 6)
  Graph.distancesAgree graph [(3, 7)] [(3, 7)] ∧ Graph.distancesAgree graph [] []

test "Graph.distances improves a vertex twice" :=
  let graph: Graph Nat :=
    Graph.fromEdges
      (match
        | 0 => [(5, 9), (1, 1)]
        | 1 => [(5, 5), (2, 1)]
        | 2 => [(5, 1)]
        | _ => [])
      (0 ..< 6)
  Graph.distancesAgree graph [(0, 0)] [(0, 0), (1, 1), (2, 2), (5, 3)]

-- Past 64 bits, and at the sizes where a sentinel or a machine number ends.
test "Graph.distances with very large costs" :=
  let huge := 1267650600228229401496703205376
  let graph: Graph Nat :=
    Graph.fromEdges
      (match
        | 0 => [(1, 1152921504606846975), (2, 18446744073709551615), (5, huge + 1)]
        | 1 => [(3, 1)]
        | 2 => [(5, huge)]
        | _ => [])
      (0 ..< 6)
  Graph.distancesAgree graph [(0, 0)] [
    (0, 0),
    (1, 1152921504606846975),
    (2, 18446744073709551615),
    (3, 1152921504606846976),
    (5, huge + 1)
  ]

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
          arithmetic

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
      | Inr (Both costs others) => Witness cost (Both got (arithmetic)))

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
          let atDepth: cost = depth := arithmetic [(settledReach vertex cost was).right]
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
          Both reached (arithmetic)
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
            | Inr (Both costs others) => Void.impossible (arithmetic)
            | Inl old =>
              if lower: cost < depth then grows (cost + 1) next (closedBelow vertex cost old lower next weight edge)
              else
                let atDepth: cost = depth := arithmetic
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
      (Both (vertex cost got below => Void.impossible (Nat.notLtZero cost below)) (source member =>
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
