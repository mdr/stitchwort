--| A* search on an [`InfiniteGraph`]: the least cost of a walk from some
--| sources to a goal, guided by a heuristic that guesses each vertex's
--| remaining cost, and ended by a limit on how many vertices it expands.
--|
--| [`InfiniteGraph.aStar`] takes a goal test, [`InfiniteGraph.aStarTo`] one
--| goal vertex. A returned cost is always some walk's to a goal
--| ([`InfiniteGraph.aStarSound`]); with an admissible heuristic, one never
--| above the cost left ([`InfiniteGraph.Admissible`]), it is the least
--| ([`InfiniteGraph.aStarAdmissible`]), and a consistent heuristic
--| ([`InfiniteGraph.Consistent`]) is admissible
--| ([`InfiniteGraph.aStarShortest`]). The queue is Dijkstra's
--| (`Graph.searchFrom`), keyed by the cost so far plus the heuristic.
--|
--| A search answers with an [`InfiniteGraph.Search`]: `Found` a cost, or
--| `Unreachable` when no goal can be reached ([`InfiniteGraph.aStarUnreachable`]),
--| or `GaveUp` when it ran out of expansions before it could tell. With a
--| consistent heuristic it expands each vertex at most once, so it gives up
--| only after expanding more different reachable vertices than its limit
--| ([`InfiniteGraph.aStarGaveUp`]), and a limit no smaller than a proved
--| bound on them ([`InfiniteGraph.Bounded`]) is never passed
--| ([`InfiniteGraph.aStarOfBound`]).
--|
--| [`InfiniteGraph.aStarPath`] also returns the path of vertices it found,
--| and answers exactly as `aStar` does ([`InfiniteGraph.aStarPathAgrees`]).

import InfiniteGraph.Search (Found, Unreachable, GaveUp)

-- The result

--| How a search with a limit ended: `Found` a value, `Unreachable` when it
--| searched every vertex it could reach and none is a goal, or `GaveUp` when
--| its limit ran out first, so it knows nothing about the vertices it
--| didn't reach. A limit that runs out is never taken for "no": only
--| `Unreachable` says that. [`InfiniteGraph.Search.orFail`] and
--| [`InfiniteGraph.Search.orNone`] turn the last two into a failure.
type InfiniteGraph.Search (a: Type) = | Found (value: a) | Unreachable | GaveUp

--| The value of a search that found one, and `None` when it did not;
--| `GaveUp` fails with `gaveUp`, and `Unreachable` is `None`, so a caller
--| who expects the limit to be enough, but accepts "no goal", gets both.
--| `search.orFail unreachable gaveUp` instead fails on both.
def InfiniteGraph.Search.orNone (search: InfiniteGraph.Search a) (gaveUp: Text): {Fail} Option a := match search with
  | Found value => Some value
  | Unreachable => None
  | GaveUp => Fail.fail gaveUp

--| The value of a search that found one; `Unreachable` fails with the
--| message `unreachable` and `GaveUp` with `gaveUp`, so a caller who needs
--| an answer gets a loud stop for either way of not having one, saying
--| which. The search itself stays pure and returns data.
def InfiniteGraph.Search.orFail (search: InfiniteGraph.Search a) (unreachable gaveUp: Text): {Fail} a :=
  match search with
    | Found value => value
    | Unreachable => Fail.fail unreachable
    | GaveUp => Fail.fail gaveUp

--| Every value `search.orNone gaveUp` gives says what the search found: `Some
--| v` when it `Found v`, and `None` when it was `Unreachable`; a search that
--| `GaveUp` has no result. This is the form a proof needs, since `None` alone
--| would not tell it which of the two the search was.
theorem InfiniteGraph.Search.orNoneSpec ∀ (search: InfiniteGraph.Search a) (gaveUp: Text):
    Effect.Always
      (match
        | Some v => search = Found v
        | None => search = Unreachable)
      (search.orNone gaveUp) :=
  match search with
    | Found value => byComputing
    | Unreachable => byComputing
    | GaveUp => y => Empty.impossible y

--| Every value `search.orFail unreachable gaveUp` gives is what the search
--| found.
theorem InfiniteGraph.Search.orFailSpec ∀ (search: InfiniteGraph.Search a) (unreachable gaveUp: Text):
    Effect.Always (x => search = Found x) (search.orFail unreachable gaveUp) :=
  match search with
    | Found value => byComputing
    | Unreachable => y => Empty.impossible y
    | GaveUp => y => Empty.impossible y

--| `Unit` (true) for a `Found` and `Void` (false) for the other two: how
--| `Found x ≠ Unreachable` is proved.
def InfiniteGraph.Search.IsFound: (search: InfiniteGraph.Search a) → Prop
  | Found _ => Unit
  | Unreachable => Void
  | GaveUp => Void

--| `Unit` (true) for `Unreachable` and `Void` (false) for the other two.
def InfiniteGraph.Search.IsUnreachable: (search: InfiniteGraph.Search a) → Prop
  | Found _ => Void
  | Unreachable => Unit
  | GaveUp => Void

--| A found value is not "unreachable".
theorem InfiniteGraph.Search.foundNotUnreachable ∀ (x: a): (Found x: InfiniteGraph.Search a) ≠ Unreachable
  | p => J (y q => InfiniteGraph.Search.IsFound y) Trivial p

--| A found value is not "gave up".
theorem InfiniteGraph.Search.foundNotGaveUp ∀ (x: a): (Found x: InfiniteGraph.Search a) ≠ GaveUp
  | p => J (y q => InfiniteGraph.Search.IsFound y) Trivial p

--| "Unreachable" is not a found value.
theorem InfiniteGraph.Search.unreachableNotFound ∀ (x: a): (Unreachable: InfiniteGraph.Search a) ≠ Found x
  | p => InfiniteGraph.Search.foundNotUnreachable x p.flipped

--| "Gave up" is not a found value.
theorem InfiniteGraph.Search.gaveUpNotFound ∀ (x: a): (GaveUp: InfiniteGraph.Search a) ≠ Found x
  | p => InfiniteGraph.Search.foundNotGaveUp x p.flipped

--| "Gave up" is not "unreachable".
theorem InfiniteGraph.Search.gaveUpNotUnreachable: (GaveUp: InfiniteGraph.Search a) ≠ Unreachable
  | p => J (y q => InfiniteGraph.Search.IsUnreachable y) Trivial p.flipped

--| `Found` is one-to-one.
theorem InfiniteGraph.Search.foundInjective ∀ [x y: a] (h: (Found x: InfiniteGraph.Search a) = Found y): x = y :=
  Eq.cong
    (match
      | Found value => value
      | _ => x)
    h

--| The value of a search that found one, `None` for `Unreachable`; `never`
--| proves the search did not give up, so there is no third case to answer
--| (and no `Fail`). It is how a bound's proof removes `GaveUp`
--| ([`InfiniteGraph.aStarBounded`]); [`InfiniteGraph.Search.orNone`] is the
--| form for a search that may give up.
def InfiniteGraph.Search.toOption (search: InfiniteGraph.Search a) (never: search ≠ GaveUp): Option a :=
  match search, never with
    | Found value, _ => Some value
    | Unreachable, _ => None
    | GaveUp, never => Void.absurd (never byComputing)

--| A search that did not give up found a value or is unreachable.
theorem InfiniteGraph.Search.foundOrUnreachable ∀ (search: InfiniteGraph.Search a)
    (never: search ≠ GaveUp):
    (∃ (value: a) => search = Found value) ∨ search = Unreachable :=
  match search, never with
    | Found value, _ => Inl (Witness value byComputing)
    | Unreachable, _ => Inr byComputing
    | GaveUp, never => Void.impossible (never byComputing)

--| `toOption` is `Some value` exactly when the search found `value`.
theorem InfiniteGraph.Search.toOptionSome ∀ (search: InfiniteGraph.Search a)
    (never: search ≠ GaveUp) (value: a):
    (search.toOption never = Some value) ↔ search = Found value :=
  match search, never with
    | Found found, _ => {
      forward = same => (rewrite Option.someInjective same),
      backward = same => rewrite InfiniteGraph.Search.foundInjective same
    }
    | Unreachable, _ => {
      forward = same => Void.impossible (Option.noneNotSome value same),
      backward = same => Void.impossible (InfiniteGraph.Search.unreachableNotFound value same)
    }
    | GaveUp, never => Void.impossible (never byComputing)

--| `toOption` is `None` exactly when the search is `Unreachable`.
theorem InfiniteGraph.Search.toOptionNone ∀ (search: InfiniteGraph.Search a)
    (never: search ≠ GaveUp):
    (search.toOption never = None) ↔ search = Unreachable :=
  match search, never with
    | Found found, _ => {
      forward = same => Void.impossible (Option.someNotNone found same),
      backward = same => Void.impossible (InfiniteGraph.Search.foundNotUnreachable found same)
    }
    | Unreachable, _ => { forward = same => byComputing, backward = same => byComputing }
    | GaveUp, never => Void.impossible (never byComputing)

-- Heuristics

--| `heuristic` drops by no more than an edge costs along each edge, and is 0
--| at every goal. Then it never guesses above the cost of any walk to a goal
--| ([`InfiniteGraph.consistentAdmissible`]), and A* finds the least cost
--| ([`InfiniteGraph.aStarShortest`]). The heuristic that is 0 everywhere is
--| consistent, and A* with it is Dijkstra's search.
def InfiniteGraph.Consistent (graph: InfiniteGraph v) (heuristic: v → Nat) (goal: v → Bool): Prop :=
  (∀ (vertex next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → heuristic vertex ≤ weight + heuristic next)
    ∧ (∀ (vertex: v) => goal vertex → heuristic vertex = 0)

--| `heuristic` never guesses above the cost of a walk from a vertex to a
--| goal. A* with such a heuristic finds the least cost
--| ([`InfiniteGraph.aStarAdmissible`]).
def InfiniteGraph.Admissible (graph: InfiniteGraph v) (heuristic: v → Nat) (goal: v → Bool): Prop :=
  ∀ (vertex: v) (path: List (v, Nat)) (finish: v) => graph.Walk vertex path finish
    → goal finish
    → heuristic vertex ≤ Graph.cost path

--| A consistent heuristic is no more than the cost of a walk to a goal: it
--| drops by at most each edge's cost along the walk, to 0 at the goal.
theorem InfiniteGraph.consistentBelow ∀ (graph: InfiniteGraph v) (heuristic: v → Nat) (goal: v → Bool)
    (consistent: graph.Consistent heuristic goal) (vertex: v) (path: List (v, Nat)) (finish: v)
    (walked: graph.Walk vertex path finish) (atGoal: goal finish):
    heuristic vertex ≤ Graph.cost path :=
  let (dropsByEdges, zeroAtGoals) := consistent
  match path, walked with
    | [], walked => rewrite walked, Graph.costNil [v := v] then arithmetic [zeroAtGoals finish atGoal]
    | [(next, weight), ..rest], (Both edge later) =>
      let onward := InfiniteGraph.consistentBelow graph heuristic goal consistent next rest finish later atGoal
      rewrite Graph.costCons next weight rest then arithmetic [dropsByEdges vertex next weight edge]

--| A consistent heuristic is admissible.
theorem InfiniteGraph.consistentAdmissible ∀ (graph: InfiniteGraph v) (heuristic: v → Nat)
    (goal: v → Bool) (consistent: graph.Consistent heuristic goal):
    graph.Admissible heuristic goal :=
  InfiniteGraph.consistentBelow graph heuristic goal consistent

-- The search

--| One expansion's edges, out of a vertex reached for `cost`: each edge
--| reaches its vertex for `cost` plus the edge's, and when that is less than
--| `best` has for the vertex, the vertex is queued for it, keyed by it plus
--| the heuristic, and the cost kept in `best`. A queue entry is `(key,
--| (cost, vertex))`, so the queue pops the least key first.
@[tailrec]
def InfiniteGraph.aStarRelax [auto ord: Ord v] (costs: Graph.Costs v t) (heuristic: v → Nat) (cost: Nat):
    (edges: List (v, Nat)) → (queue: Set (Nat, (Nat, v))) → (best: t) → (Set (Nat, (Nat, v)), t)
  | [], queue, best => (queue, best)
  | [(next, weight), ..rest], queue, best =>
    if Graph.improves costs best next (cost + weight) then
      InfiniteGraph.aStarRelax costs heuristic cost rest
        (queue.insert (cost + weight + heuristic next, (cost + weight, next)))
        (costs.set best next (cost + weight))
    else InfiniteGraph.aStarRelax costs heuristic cost rest queue best

--| A* from a popped queue: `popped` is the entry with the least key and the
--| rest of the queue, or nothing when the queue is empty, and `best` the
--| least cost each vertex has been queued for. A popped goal's cost is the
--| answer, `Found`. An entry whose vertex `best` has for less is dropped, as
--| Dijkstra drops one whose vertex is settled. Any other entry expands its
--| vertex, relaxing its edges, while `expansions` lasts; with none left the
--| search is `GaveUp`, and with an empty queue it is `Unreachable`. A vertex may be expanded again, for less, when the
--| heuristic is not consistent.
@[tailrec]
def InfiniteGraph.aStarFrom [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t) (heuristic: v → Nat)
    (goal: v → Bool) (expansions: Nat) (best: t) (popped: Option ((Nat, (Nat, v)), Set (Nat, (Nat, v)))):
    InfiniteGraph.Search Nat
    decreasing (expansions, Graph.poppedSize popped)
:=
  match popped with
    | None => Unreachable
    | Some ((_, (cost, vertex)), rest) =>
      if goal vertex then Found cost
      else if costs.get best vertex == Some cost then
        match expansions with
          | Zero => GaveUp
          | Succ fewer =>
            let relaxed := InfiniteGraph.aStarRelax costs heuristic cost (graph.edges vertex) rest best
            graph.aStarFrom costs heuristic goal fewer relaxed.snd relaxed.fst.popMin
      else
        graph.aStarFrom costs heuristic goal expansions best rest.popMin
          [decreasing := Nat.LexLess.Second byComputing (arithmetic [Graph.poppedSizeAtMost rest])]

--| [`InfiniteGraph.aStar`] with its costs in tables of `costs`.
def InfiniteGraph.aStarWith [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat):
    InfiniteGraph.Search Nat :=
  let start := InfiniteGraph.aStarRelax costs heuristic 0 (sources.map (source => (source, 0))) Set.empty costs.empty
  graph.aStarFrom costs heuristic goal expansions start.snd start.fst.popMin

--| A* search: the least cost of a walk from one of the `sources` to a
--| vertex `goal` holds at, expanding at most `expansions` vertices. It
--| returns `Found` the cost, `Unreachable` when no goal is reachable from the
--| sources ([`InfiniteGraph.aStarUnreachable`], for any heuristic), and
--| `GaveUp` when it would need to expand more vertices: only then does a
--| bigger limit help.
--|
--| `heuristic` guesses each vertex's cost to a goal, and the search expands
--| first the vertices whose cost so far plus guess is least. A returned cost
--| is some walk's ([`InfiniteGraph.aStarSound`]). With a consistent
--| heuristic, one that drops by no more than an edge costs and is 0 at the
--| goals, it is the least of any walk's ([`InfiniteGraph.aStarShortest`]),
--| and admissible is enough ([`InfiniteGraph.aStarAdmissible`]). With a
--| heuristic of 0 it is Dijkstra's search. For a grid walk at a cost of 1 a
--| step, the Manhattan distance to the goal is consistent.
--|
--| Each expansion does a map lookup per edge out of the vertex, and a map
--| insert and a queue insert per edge that reaches its vertex for less than
--| before. Unlike `Graph.distances` it needs no list of vertices, so it
--| suits state spaces too large to list.
def InfiniteGraph.aStar [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (expansions: Nat):
    InfiniteGraph.Search Nat :=
  graph.aStarWith Graph.mapCosts sources heuristic goal expansions

--| [`InfiniteGraph.aStar`] to one `target` vertex: the least cost of a walk
--| from one of the `sources` to it, expanding at most `expansions` vertices.
--| [`InfiniteGraph.aStarToShortest`] says it is the least.
def InfiniteGraph.aStarTo [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (target: v) (expansions: Nat):
    InfiniteGraph.Search Nat :=
  graph.aStar sources heuristic (vertex => vertex == target) expansions

-- Tests

test "InfiniteGraph.aStar on a grid" :=
  -- A 6 by 4 grid, a step costing 1, with a wall down column 2 that leaves
  -- a gap at row 3.
  let grid := InfiniteGraph.fromNeighbours ((x, y) =>
    [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)].filter ((nextX, nextY) =>
      (nextX != x || nextY != y) && nextX < 6 && nextY < 4 && (nextX != 2 || nextY == 3)))
  let distance := (a b: Nat) => if a < b then b - a else a - b
  let target := (5, 0)
  let manhattan := (x, y) => distance x target.fst + distance y target.snd
  let levels := grid.breadthFirstWithin [(0, 0)] (steps := 100)
  levels.get target == Some 11
    ∧ grid.aStarTo [(0, 0)] (heuristic := _ => 0) target (expansions := 100) == Found 11
    ∧ grid.aStarTo [(0, 0)] (heuristic := manhattan) target (expansions := 100) == Found 11
    ∧ grid.aStarTo [(1, 1), (4, 3)] (heuristic := manhattan) target (expansions := 100) == Found 4
    ∧ grid.aStar [(0, 0)] (heuristic := _ => 0) (goal := (x, _) => x == 3) (expansions := 100) == Found 6
    ∧ grid.aStarTo [(0, 0)] (heuristic := manhattan) (0, 0) (expansions := 0) == Found 0
    -- The wall leaves no shortcut: every other cell is expanded first.
    ∧ grid.aStarTo [(0, 0)] (heuristic := manhattan) target (expansions := 19) == GaveUp
    ∧ grid.aStarTo [(0, 0)] (heuristic := manhattan) target (expansions := 20) == Found 11
    -- Nothing reaches (7, 7), nor anything from no sources.
    ∧ grid.aStarTo [(0, 0)] (heuristic := _ => 0) (7, 7) (expansions := 1000) == Unreachable
    ∧ grid.aStarTo [] (heuristic := _ => 0) (0, 0) (expansions := 1000) == Unreachable

test "InfiniteGraph.aStar expands fewer vertices with a heuristic" :=
  let grid := InfiniteGraph.fromNeighbours ((x, y) =>
    [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)].filter ((nextX, nextY) =>
      (nextX != x || nextY != y) && nextX < 10 && nextY < 10))
  let target := (9, 0)
  let manhattan := (x, y) => (if x < 9 then 9 - x else x - 9) + y
  grid.aStarTo [(0, 0)] (heuristic := manhattan) target (expansions := 9) == Found 9
    ∧ grid.aStarTo [(0, 0)] (heuristic := manhattan) target (expansions := 8) == GaveUp
    ∧ grid.aStarTo [(0, 0)] (heuristic := _ => 0) target (expansions := 54) == Found 9
    ∧ grid.aStarTo [(0, 0)] (heuristic := _ => 0) target (expansions := 53) == GaveUp

test "InfiniteGraph.aStar follows the edges' costs" :=
  let graph := InfiniteGraph.fromEdges (n =>
    if n == 0 then [(1, 5), (2, 1)]
    else if n == 2 then [(1, 1)]
    else [])
  graph.aStarTo [0] (heuristic := _ => 0) 1 (expansions := 10) == Found 2
    ∧ graph.aStarTo [0] (heuristic := _ => 0) 3 (expansions := 10) == Unreachable

test "InfiniteGraph.aStar gives up past its expansions on an infinite graph" :=
  let counting := InfiniteGraph.fromNeighbours (n => [n + 1])
  counting.aStarTo [0] (heuristic := n => 50 - n) 50 (expansions := 50) == Found 50
    ∧ counting.aStarTo [0] (heuristic := n => 50 - n) 50 (expansions := 49) == GaveUp
    ∧ counting.aStar [0] (heuristic := _ => 0) (goal := _ => False) (expansions := 1000) == GaveUp

test "InfiniteGraph.Search.orFail and orNone" :=
  let found := (Found 3: InfiniteGraph.Search Nat)
  let none := (Unreachable: InfiniteGraph.Search Nat)
  let gaveUp := (GaveUp: InfiniteGraph.Search Nat)
  Fail.toResult (() => found.orFail "no" "gave up") == Ok 3
    ∧ Fail.toResult (() => none.orFail "no" "gave up") == Err "no"
    ∧ Fail.toResult (() => gaveUp.orFail "no" "gave up") == Err "gave up"
    ∧ Fail.toResult (() => found.orNone "gave up") == Ok (Some 3)
    ∧ Fail.toResult (() => none.orNone "gave up") == Ok None
    ∧ Fail.toResult (() => gaveUp.orNone "gave up") == Err "gave up"

-- Its spec

--| What A* returns, for a `reach`: a cost it returns reaches some goal, and
--| when the heuristic is admissible, no walk from a source to a goal costs
--| less.
def InfiniteGraph.AStarResult (graph: InfiniteGraph v) (sources: List v) (reach: v → Nat → Prop) (heuristic: v → Nat)
    (goal: v → Bool) (result: InfiniteGraph.Search Nat):
    Prop :=
  ∀ (cost: Nat) => result = Found cost
    → (∃ (vertex: v) => (goal vertex) ∧ reach vertex cost)
      ∧ (graph.Admissible heuristic goal
        → ∀ (source: v) (path: List (v, Nat)) (finish: v) => source ∈ sources
          → graph.Walk source path finish
          → goal finish
          → cost ≤ Graph.cost path)

--| What holds at each step of A*: each queued entry is keyed by its cost
--| plus the heuristic, and reaches its vertex for its cost; each source is
--| in `best` for 0; and each vertex in `best` is either still queued for its
--| cost there, or expanded for it: not a goal, and each of its edges leads
--| to a vertex `best` has for no more than the two together.
def InfiniteGraph.AStarState [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t) (sources: List v)
    (reach: v → Nat → Prop) (heuristic: v → Nat) (goal: v → Bool) (queue: Set (Nat, (Nat, v))) (best: t):
    Prop :=
  (∀ (key cost: Nat) (vertex: v) => (key, (cost, vertex)) ∈ queue → (key = cost + heuristic vertex) ∧ reach vertex cost)
    ∧ ((∀ (source ∈ sources) => Graph.BoundBy (costs.get best) 0 source)
      ∧ (∀ (vertex: v) (cost: Nat) => costs.get best vertex = Some cost
        → ((cost + heuristic vertex, (cost, vertex)) ∈ queue)
          ∨ ((goal vertex = False)
            ∧ (∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex
              → Graph.BoundBy (costs.get best) (cost + weight) next))))

--| Relaxing edges keeps what the queue had.
theorem InfiniteGraph.aStarRelaxKeeps ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (heuristic: v → Nat) (cost: Nat)
    (edges: List (v, Nat)) (queue: Set (Nat, (Nat, v))) (best: t) (entry: (Nat, (Nat, v)))
    (there: entry ∈ queue):
    entry ∈ (InfiniteGraph.aStarRelax costs heuristic cost edges queue best).fst :=
  match edges with
    | [] => there
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | True =>
          InfiniteGraph.aStarRelaxKeeps costs heuristic cost rest
            (queue.insert (cost + weight + heuristic next, (cost + weight, next)))
            (costs.set best next (cost + weight))
            entry
            (Set.containsInsertMono queue (cost + weight + heuristic next, (cost + weight, next)) entry there)
        | False => InfiniteGraph.aStarRelaxKeeps costs heuristic cost rest queue best entry there

--| Relaxing edges queues nothing but each edge's vertex for `cost` plus the
--| edge's, keyed by that plus the heuristic.
theorem InfiniteGraph.aStarRelaxAdded ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (heuristic: v → Nat) (cost: Nat)
    (edges: List (v, Nat)) (queue: Set (Nat, (Nat, v))) (best: t) (key total: Nat) (vertex: v)
    (there: (key, (total, vertex)) ∈ (InfiniteGraph.aStarRelax costs heuristic cost edges queue best).fst):
    ((key, (total, vertex)) ∈ queue)
      ∨ (∃ (weight: Nat) => ((vertex, weight) ∈ edges) ∧ (total = cost + weight) ∧ (key = total + heuristic vertex)) :=
  match edges with
    | [] => Inl there
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | False =>
          match InfiniteGraph.aStarRelaxAdded costs heuristic cost rest queue best key total vertex there with
            | Inl old => Inl old
            | Inr (Witness found (Both member facts)) => Inr (Witness found (Both (Inr member) facts))
        | True =>
          let entry := (cost + weight + heuristic next, (cost + weight, next))
          match InfiniteGraph.aStarRelaxAdded costs heuristic cost rest
            (queue.insert entry)
            (costs.set best next (cost + weight))
            key
            total
            vertex
            there with
            | Inr (Witness found (Both member facts)) => Inr (Witness found (Both (Inr member) facts))
            | Inl inserted =>
              match Set.containsInsertElim queue entry (key, (total, vertex)) inserted with
                | Inr old => Inl old
                | Inl same =>
                  let sameVertex: vertex = next := Eq.cong .snd.snd same
                  let sameTotal: total = cost + weight := Eq.cong .snd.fst same
                  let sameKey: key = cost + weight + heuristic next := Eq.cong Pair.fst same
                  Inr
                    (Witness weight
                      (Both
                        (Inl (Eq.cong (found => (found, weight)) sameVertex.flipped))
                        (Both sameTotal (rewrite sameKey, sameTotal, sameVertex))))

--| Each cost relaxing edges records in `best` was there before, or is
--| queued, keyed by it plus the heuristic.
theorem InfiniteGraph.aStarRelaxBest ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (heuristic: v → Nat) (cost: Nat)
    (edges: List (v, Nat)) (queue: Set (Nat, (Nat, v))) (best: t) (vertex: v) (found: Nat)
    (got: costs.get (InfiniteGraph.aStarRelax costs heuristic cost edges queue best).snd vertex = Some found):
    (costs.get best vertex = Some found)
      ∨ ((found + heuristic vertex, (found, vertex)) ∈ (InfiniteGraph.aStarRelax costs heuristic cost edges queue
          best).fst) :=
  match edges with
    | [] => Inl got
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | False => InfiniteGraph.aStarRelaxBest costs heuristic cost rest queue best vertex found got
        | True =>
          let entry := (cost + weight + heuristic next, (cost + weight, next))
          let more := queue.insert entry
          match InfiniteGraph.aStarRelaxBest costs heuristic cost rest more
            (costs.set best next (cost + weight))
            vertex
            found
            got with
            | Inr queued => Inr queued
            | Inl inserted =>
              match costs.getSetCases inserted with
                | Inr old => Inl old
                | Inl (Both same costsEqual) =>
                  Inr
                    (rewrite same, costsEqual then
                      InfiniteGraph.aStarRelaxKeeps costs heuristic cost rest more
                        (costs.set best next (cost + weight))
                        entry
                        (Set.containsInsert entry queue))

--| Relaxing edges never raises a cost `best` has.
theorem InfiniteGraph.aStarRelaxLowers ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (heuristic: v → Nat) (cost: Nat)
    (edges: List (v, Nat)) (queue: Set (Nat, (Nat, v))) (best: t) (vertex: v) (known: Nat)
    (got: costs.get best vertex = Some known):
    Graph.BoundBy (costs.get (InfiniteGraph.aStarRelax costs heuristic cost edges queue best).snd) known vertex :=
  match edges with
    | [] => Witness known (Both got (Nat.leRefl known))
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | False => InfiniteGraph.aStarRelaxLowers costs heuristic cost rest queue best vertex known got
        | True =>
          let more := queue.insert (cost + weight + heuristic next, (cost + weight, next))
          let lowered := costs.set best next (cost + weight)
          match same: vertex == next with
            | True =>
              let equal := same.read
              let less := Graph.improvesTrue costs best next (cost + weight) better known (rewrite <- equal then got)
              let (Witness found (Both final le)) :=
                InfiniteGraph.aStarRelaxLowers costs heuristic cost rest more lowered vertex
                  (cost + weight)
                  (rewrite equal then costs.getSet best next (cost + weight))
              Witness found (Both final (arithmetic))
            | False =>
              InfiniteGraph.aStarRelaxLowers costs heuristic cost rest more lowered vertex known
                (Eq.trans (costs.getSetOther best next (cost + weight) vertex same.read) got)

--| A bound `best` gives still holds after relaxing edges.
theorem InfiniteGraph.aStarRelaxBound ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (heuristic: v → Nat) (cost: Nat)
    (edges: List (v, Nat)) (queue: Set (Nat, (Nat, v))) (best: t) (bound: Nat) (vertex: v)
    (before: Graph.BoundBy (costs.get best) bound vertex):
    Graph.BoundBy (costs.get (InfiniteGraph.aStarRelax costs heuristic cost edges queue best).snd) bound vertex :=
  let (Witness known (Both got le)) := before
  Graph.boundByWeaken _ known bound vertex
    (InfiniteGraph.aStarRelaxLowers costs heuristic cost edges queue best vertex known got)
    le

--| After relaxing edges, `best` has each edge's vertex for no more than
--| `cost` plus the edge's.
theorem InfiniteGraph.aStarRelaxCovers ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (heuristic: v → Nat) (cost: Nat)
    (edges: List (v, Nat)) (queue: Set (Nat, (Nat, v))) (best: t) (next: v) (weight: Nat)
    (member: (next, weight) ∈ edges):
    Graph.BoundBy
      (costs.get (InfiniteGraph.aStarRelax costs heuristic cost edges queue best).snd)
      (cost + weight)
      next :=
  match edges, member with
    | [], member => member.impossible
    | [(first, firstWeight), ..rest], Inr later =>
      match better: Graph.improves costs best first (cost + firstWeight) with
        | False => InfiniteGraph.aStarRelaxCovers costs heuristic cost rest queue best next weight later
        | True =>
          InfiniteGraph.aStarRelaxCovers costs heuristic cost rest
            (queue.insert (cost + firstWeight + heuristic first, (cost + firstWeight, first)))
            (costs.set best first (cost + firstWeight))
            next
            weight
            later
    | [(first, firstWeight), ..rest], Inl here =>
      rewrite <- Eq.cong Pair.fst here, <- Eq.cong Pair.snd here then
        match better: Graph.improves costs best first (cost + firstWeight) with
          | False =>
            let (Witness known (Both got le)) := Graph.improvesFalse costs best first (cost + firstWeight) better
            Graph.boundByWeaken _ known
              (cost + firstWeight)
              first
              (InfiniteGraph.aStarRelaxLowers costs heuristic cost rest queue best first known got)
              le
          | True =>
            InfiniteGraph.aStarRelaxLowers costs heuristic cost rest
              (queue.insert (cost + firstWeight + heuristic first, (cost + firstWeight, first)))
              (costs.set best first (cost + firstWeight))
              first
              (cost + firstWeight)
              (costs.getSet best first (cost + firstWeight))

--| Dropping a popped entry whose vertex `best` doesn't have for its cost
--| keeps the search state: no vertex in `best` is waiting on that entry.
theorem InfiniteGraph.aStarSkipKeeps ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (reach: v → Nat → Prop) (heuristic: v → Nat) (goal: v → Bool) (queue: Set (Nat, (Nat, v)))
    (best: t) (key cost: Nat) (vertex: v)
    (stale: costs.get best vertex ≠ Some cost)
    (invariant: InfiniteGraph.AStarState graph costs sources reach heuristic goal queue best):
    InfiniteGraph.AStarState graph costs sources reach heuristic goal (queue.remove (key, (cost, vertex))) best :=
  let (queuedReach, sourcesBound, bestOpen) := invariant
  (
    (otherKey otherCost other there =>
      queuedReach otherKey otherCost other (Set.containsOfRemove queue (key, (cost, vertex)) _ there)),
    sourcesBound,
    (other otherCost got =>
      match bestOpen other otherCost got with
        | Inr expanded => Inr expanded
        | Inl queued =>
          if same: (otherCost + heuristic other, (otherCost, other)) = (key, (cost, vertex)) then
            let sameVertex: other = vertex := Eq.cong .snd.snd same
            let sameCost: otherCost = cost := Eq.cong .snd.fst same
            Void.impossible (stale (rewrite <- sameVertex, <- sameCost then got))
          else Inl (Eq.trans (Set.containsRemoveOther queue (key, (cost, vertex)) _ same) queued))
  )

--| Expanding the popped vertex, the one `best` has for the popped cost,
--| keeps the search state: it is no longer queued for that cost, but it is
--| now expanded for it.
theorem InfiniteGraph.aStarExpandKeeps ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (reach: v → Nat → Prop) (heuristic: v → Nat) (goal: v → Bool)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight))
    (queue: Set (Nat, (Nat, v))) (best: t) (key cost: Nat) (vertex: v)
    (least: queue.min = Some (key, (cost, vertex)))
    (current: costs.get best vertex = Some cost)
    (notGoal: goal vertex = False)
    (invariant: InfiniteGraph.AStarState graph costs sources reach heuristic goal queue best):
    InfiniteGraph.AStarState graph costs sources reach heuristic goal
      (InfiniteGraph.aStarRelax costs heuristic cost (graph.edges vertex) (queue.remove (key, (cost, vertex))) best).fst
      (InfiniteGraph.aStarRelax costs heuristic cost
        (graph.edges vertex)
        (queue.remove (key, (cost, vertex)))
        best).snd :=
  let (queuedReach, sourcesBound, bestOpen) := invariant
  let popped := (key, (cost, vertex))
  let rest := queue.remove popped
  let edges := graph.edges vertex
  let relaxed := InfiniteGraph.aStarRelax costs heuristic cost edges rest best
  let (_, reached) := queuedReach key cost vertex (Set.containsMin queue popped least)
  (
    (otherKey otherCost other there =>
      match InfiniteGraph.aStarRelaxAdded costs heuristic cost edges rest best otherKey otherCost other there with
        | Inl inRest => queuedReach otherKey otherCost other (Set.containsOfRemove queue popped _ inRest)
        | Inr (Witness weight (Both edge (Both sameCost sameKey))) =>
          Both sameKey (rewrite sameCost then edgesReach vertex cost reached other weight edge)),
    (source member =>
      InfiniteGraph.aStarRelaxBound costs heuristic cost edges rest best 0 source (sourcesBound source member)),
    (other otherCost got =>
      match InfiniteGraph.aStarRelaxBest costs heuristic cost edges rest best other otherCost got with
        | Inr queued => Inl queued
        | Inl old =>
          match bestOpen other otherCost old with
            | Inr (Both otherNotGoal leads) =>
              Inr
                (Both otherNotGoal (neighbour weight edge =>
                  InfiniteGraph.aStarRelaxBound costs heuristic cost edges rest best
                    (otherCost + weight)
                    neighbour
                    (leads neighbour weight edge)))
            | Inl queued =>
              if same: (otherCost + heuristic other, (otherCost, other)) = popped then
                let sameVertex: other = vertex := Eq.cong .snd.snd same
                let sameCost: otherCost = cost := Eq.cong .snd.fst same
                Inr
                  (rewrite sameVertex, sameCost then
                    Both notGoal (neighbour weight edge =>
                      InfiniteGraph.aStarRelaxCovers costs heuristic cost edges rest best neighbour weight edge))
              else
                Inl
                  (InfiniteGraph.aStarRelaxKeeps costs heuristic cost edges rest best _
                    (Eq.trans (Set.containsRemoveOther queue popped _ same) queued)))
  )

--| With an admissible heuristic, the least key queued is no more than the
--| cost of any walk to a goal from a vertex `best` has, plus what `best`
--| has for it. Along the walk, each vertex in `best` is either queued, for
--| a key no more than its cost plus the cost left, or expanded, not a goal,
--| so the walk goes on to a vertex `best` has for no more.
theorem InfiniteGraph.aStarLeast ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t) (sources: List v)
    (reach: v → Nat → Prop) (heuristic: v → Nat) (goal: v → Bool) (admissible: graph.Admissible heuristic goal)
    (queue: Set (Nat, (Nat, v))) (best: t) (key: Nat) (least: (Nat, v))
    (found: queue.min = Some (key, least))
    (invariant: InfiniteGraph.AStarState graph costs sources reach heuristic goal queue best):
    ∀ (vertex: v) (bound: Nat) => Graph.BoundBy (costs.get best) bound vertex
      → ∀ (path: List (v, Nat)) (finish: v) => graph.Walk vertex path finish
        → goal finish
        → key ≤ bound + Graph.cost path
  | vertex, bound, before, path, finish, walked, atGoal =>
    let (_, _, bestOpen) := invariant
    let (Witness known (Both got le)) := before
    match bestOpen vertex known got with
      | Inl queued =>
        let below := Graph.minLeast queue key least found (known + heuristic vertex) (known, vertex) queued
        arithmetic [admissible vertex path finish walked atGoal]
      | Inr (Both notGoal leads) =>
        match path, walked with
          | [], walked =>
            let atVertex: goal vertex = True := rewrite walked then atGoal
            Void.impossible (Bool.falseNotTrue (Eq.trans notGoal.flipped atVertex))
          | [(next, weight), ..rest], (Both edge later) =>
            let onward :=
              InfiniteGraph.aStarLeast graph costs sources reach heuristic goal admissible queue best key least found
                  invariant next
                  (known + weight)
                  (leads next weight edge)
                  rest
                  finish
                  later
                  atGoal
            rewrite Graph.costCons next weight rest then arithmetic

--| A* from any search state returns what `AStarResult` says. A popped goal
--| is reached for its cost, and with an admissible heuristic,
--| [`InfiniteGraph.aStarLeast`] from each source bounds every walk's cost
--| below by the popped key, which is the cost plus the goal's heuristic.
theorem InfiniteGraph.aStarFromCorrect ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (reach: v → Nat → Prop) (heuristic: v → Nat) (goal: v → Bool)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight)) (expansions: Nat)
    (queue: Set (Nat, (Nat, v))) (best: t) (popped: Option ((Nat, (Nat, v)), Set (Nat, (Nat, v))))
    (found: queue.popMin = popped)
    (invariant: InfiniteGraph.AStarState graph costs sources reach heuristic goal queue best):
    InfiniteGraph.AStarResult graph sources reach heuristic goal
      (graph.aStarFrom costs heuristic goal expansions best popped)
    decreasing (expansions, queue.size)
:=
  rewrite InfiniteGraph.aStarFrom.unfold graph costs heuristic goal expansions best popped then
    match popped with
      | None => result none => (InfiniteGraph.Search.unreachableNotFound result none).impossible
      | Some ((key, (cost, vertex)), rest) =>
        let (least, restIs) := Set.popMinSome queue (key, (cost, vertex)) rest found
        match isGoal: goal vertex with
          | True =>
            let (queuedReach, sourcesBound, _) := invariant
            let (sameKey, reached) := queuedReach key cost vertex (Set.containsMin queue (key, (cost, vertex)) least)
            result returned =>
              let same: cost = result := InfiniteGraph.Search.foundInjective returned
              rewrite <- same then
                Both (Witness vertex (Both isGoal reached)) (admissible source path finish member walked atGoal =>
                  let bound :=
                    InfiniteGraph.aStarLeast graph costs sources reach heuristic goal admissible queue best key
                      (cost, vertex)
                      least
                      invariant
                      source
                      0
                      (sourcesBound source member)
                      path
                      finish
                      walked
                      atGoal
                  arithmetic)
          | False =>
            match current: costs.get best vertex == Some cost with
              | False =>
                InfiniteGraph.aStarFromCorrect graph costs sources reach heuristic goal edgesReach expansions rest best
                    rest.popMin byComputing
                    (rewrite restIs then
                      InfiniteGraph.aStarSkipKeeps graph costs sources reach heuristic goal queue best key cost vertex
                        (DecEq.soundFalse _ _ current)
                        invariant)
                    [decreasing := Nat.LexLess.Second byComputing
                      (Set.sizePopMin queue (key, (cost, vertex)) rest found)]
              | True =>
                match expansions with
                  | Zero => result none => (InfiniteGraph.Search.gaveUpNotFound result none).impossible
                  | Succ fewer =>
                    let relaxed := InfiniteGraph.aStarRelax costs heuristic cost (graph.edges vertex) rest best
                    InfiniteGraph.aStarFromCorrect graph costs sources reach heuristic goal edgesReach fewer relaxed.fst
                        relaxed.snd relaxed.fst.popMin byComputing
                        (rewrite restIs then
                          InfiniteGraph.aStarExpandKeeps graph costs sources reach heuristic goal edgesReach queue best
                              key cost vertex least current.read isGoal invariant)

--| The search state A* starts from, the sources relaxed into an empty queue
--| and table, holds for any `reach` that holds at each source for 0.
theorem InfiniteGraph.aStarStartState ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool)
    (reach: v → Nat → Prop) (sourcesReach: ∀ (source ∈ sources) => reach source 0):
    InfiniteGraph.AStarState graph costs sources reach heuristic goal
      (InfiniteGraph.aStarRelax costs heuristic 0 (sources.map (source => (source, 0))) Set.empty costs.empty).fst
      (InfiniteGraph.aStarRelax costs heuristic 0 (sources.map (source => (source, 0))) Set.empty costs.empty).snd :=
  let starts := sources.map (source => (source, 0))
  (
    (key cost vertex there =>
      match InfiniteGraph.aStarRelaxAdded costs heuristic 0 starts Set.empty costs.empty key cost vertex there with
        | Inl none => cases
        | Inr (Witness weight (Both member (Both sameCost sameKey))) =>
          let (Witness source (Both inSources made)) :=
            List.memMapElim (source => (source, 0)) (vertex, weight) sources member
          let sameVertex: source = vertex := Eq.cong Pair.fst made
          let zero: 0 = weight := Eq.cong Pair.snd made
          Both sameKey (rewrite sameCost, <- zero, <- sameVertex then sourcesReach source inSources)),
    (source member =>
      InfiniteGraph.aStarRelaxCovers costs heuristic 0 starts Set.empty costs.empty source 0
        (List.memMap sources source member (source => (source, 0)))),
    (vertex cost got =>
      match InfiniteGraph.aStarRelaxBest costs heuristic 0 starts Set.empty costs.empty vertex cost got with
        | Inl none => (Option.noneNotSome cost (Eq.trans (costs.getEmpty vertex).flipped none)).impossible
        | Inr queued => Inl queued)
  )

--| A* over any cost table returns what `AStarResult` says, for any `reach`
--| that holds at each source for 0 and along each edge.
theorem InfiniteGraph.aStarWithCorrect ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat) (reach: v → Nat → Prop)
    (sourcesReach: ∀ (source ∈ sources) => reach source 0)
    (edgesReach: ∀ (vertex: v) (cost: Nat) => reach vertex cost
      → ∀ (next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex → reach next (cost + weight)):
    InfiniteGraph.AStarResult graph sources reach heuristic goal
      (graph.aStarWith costs sources heuristic goal expansions) :=
  let start := InfiniteGraph.aStarRelax costs heuristic 0 (sources.map (source => (source, 0))) Set.empty costs.empty
  InfiniteGraph.aStarFromCorrect graph costs sources reach heuristic goal edgesReach expansions start.fst start.snd
      start.fst.popMin byComputing
      (InfiniteGraph.aStarStartState graph costs sources heuristic goal reach sourcesReach)

--| A walk from one of the `sources` to a goal costs `cost`, and none costs
--| less: what A* returns, as `Graph.Shortest` is what Dijkstra's search
--| returns.
def InfiniteGraph.LeastCost (graph: InfiniteGraph v) (sources: List v) (goal: v → Bool) (cost: Nat): Prop :=
  (∃ (source: v) (path: List (v, Nat)) (finish: v) => (source ∈ sources)
    ∧ (graph.Walk source path finish)
    ∧ (goal finish)
    ∧ (Graph.cost path = cost))
    ∧ (∀ (source: v) (path: List (v, Nat)) (finish: v) => source ∈ sources
      → graph.Walk source path finish
      → goal finish
      → cost ≤ Graph.cost path)

--| `InfiniteGraph.aStar` returns what `AStarResult` says, with reaching
--| taken as a walk from a source of that cost.
theorem InfiniteGraph.aStarCorrect ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (expansions: Nat):
    InfiniteGraph.AStarResult graph sources
      (vertex cost =>
        ∃ (source: v) (path: List (v, Nat)) => (source ∈ sources)
          ∧ (graph.Walk source path vertex)
          ∧ (Graph.cost path = cost))
      heuristic
      goal
      (graph.aStar sources heuristic goal expansions) :=
  InfiniteGraph.aStarWithCorrect graph Graph.mapCosts sources heuristic goal expansions
    (vertex cost =>
      ∃ (source: v) (path: List (v, Nat)) => (source ∈ sources)
        ∧ (graph.Walk source path vertex)
        ∧ (Graph.cost path = cost))
    (source member => (source, [], member, byComputing, byComputing))
    (vertex cost (source, path, member, walked, costs) next weight edge =>
      (
        source,
        path ++ [(next, weight)],
        member,
        InfiniteGraph.walkSnoc graph source path vertex walked next weight edge,
        (rewrite Graph.costAppend path [(next, weight)], Graph.costCons next weight [], Graph.costNil [v := v] then
          arithmetic)
      ))

--| A cost `InfiniteGraph.aStar` returns is the cost of a walk from one of
--| the `sources` to a goal, whatever the heuristic.
theorem InfiniteGraph.aStarSound ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (expansions cost: Nat)
    (returned: graph.aStar sources heuristic goal expansions = Found cost):
    ∃ (source: v) (path: List (v, Nat)) (finish: v) => (source ∈ sources)
      ∧ (graph.Walk source path finish)
      ∧ (goal finish)
      ∧ (Graph.cost path = cost) :=
  let (found, _) := InfiniteGraph.aStarCorrect graph sources heuristic goal expansions cost returned
  let (Witness finish (Both atGoal (source, path, member, walked, costs))) := found
  (source, path, finish, member, walked, atGoal, costs)

--| With an admissible heuristic, a cost `InfiniteGraph.aStar` returns is
--| the least cost of a walk from one of the `sources` to a goal.
theorem InfiniteGraph.aStarAdmissible ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (expansions cost: Nat) (admissible: graph.Admissible heuristic goal)
    (returned: graph.aStar sources heuristic goal expansions = Found cost):
    graph.LeastCost sources goal cost :=
  let (_, least) := InfiniteGraph.aStarCorrect graph sources heuristic goal expansions cost returned
  Both (InfiniteGraph.aStarSound graph sources heuristic goal expansions cost returned) (least admissible)

--| With a consistent heuristic, a cost `InfiniteGraph.aStar` returns is the
--| least cost of a walk from one of the `sources` to a goal.
theorem InfiniteGraph.aStarShortest ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (expansions cost: Nat) (consistent: graph.Consistent heuristic goal)
    (returned: graph.aStar sources heuristic goal expansions = Found cost):
    graph.LeastCost sources goal cost :=
  InfiniteGraph.aStarAdmissible graph sources heuristic goal expansions cost
    (InfiniteGraph.consistentAdmissible graph heuristic goal consistent)
    returned

--| With a heuristic that drops by no more than an edge costs along each edge
--| and is 0 at `target`, a cost `InfiniteGraph.aStarTo` returns is the least
--| cost of a walk from one of the `sources` to `target`.
theorem InfiniteGraph.aStarToShortest ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (target: v) (expansions cost: Nat)
    (drops: ∀ (vertex next: v) (weight: Nat) => (next, weight) ∈ graph.edges vertex
      → heuristic vertex ≤ weight + heuristic next)
    (zero: heuristic target = 0)
    (returned: graph.aStarTo sources heuristic target expansions = Found cost):
    graph.LeastCost sources (vertex => vertex == target) cost :=
  InfiniteGraph.aStarShortest graph sources heuristic
    (vertex => vertex == target)
    expansions
    cost
    (Both drops (vertex atTarget => rewrite atTarget.read then zero))
    returned

-- Unreachable

--| With nothing queued, no walk from a vertex `best` has ends at a goal:
--| each vertex in `best` is then expanded, not a goal, and each of its edges
--| leads to a vertex `best` has.
theorem InfiniteGraph.aStarEmptyNoGoal ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (reach: v → Nat → Prop) (heuristic: v → Nat) (goal: v → Bool)
    (queue: Set (Nat, (Nat, v))) (best: t)
    (empty: queue.min = None)
    (invariant: InfiniteGraph.AStarState graph costs sources reach heuristic goal queue best):
    ∀ (vertex: v) (bound: Nat) => Graph.BoundBy (costs.get best) bound vertex
      → ∀ (path: List (v, Nat)) (finish: v) => graph.Walk vertex path finish → goal finish = False
  | vertex, bound, before, path, finish, walked =>
    let (_, _, bestOpen) := invariant
    let (Witness known (Both got le)) := before
    match bestOpen vertex known got with
      | Inl queued =>
        Void.impossible
          (Bool.falseNotTrue
            (Eq.trans (Set.missingOfMinNone queue empty (known + heuristic vertex, (known, vertex))).flipped queued))
      | Inr (Both notGoal leads) =>
        match path, walked with
          | [], walked => rewrite <- walked then notGoal
          | [(next, weight), ..rest], (Both edge later) =>
            InfiniteGraph.aStarEmptyNoGoal graph costs sources reach heuristic goal queue best empty invariant next
              (known + weight)
              (leads next weight edge)
              rest
              finish
              later

--| What `Unreachable` says: no walk from one of the `sources` ends at a goal.
def InfiniteGraph.AStarNoGoal (graph: InfiniteGraph v) (sources: List v)
    (goal: v → Bool) (result: InfiniteGraph.Search Nat):
    Prop :=
  result = Unreachable
    → ∀ (source: v) (path: List (v, Nat)) (finish: v) => source ∈ sources
      → graph.Walk source path finish
      → goal finish = False

--| A* from any search state that ends with `Unreachable` has no walk from a
--| source to a goal. A search ends so only with an empty queue, and
--| [`InfiniteGraph.aStarEmptyNoGoal`] covers each walk from a source in
--| `best`; dropping a stale entry and expanding a vertex keep the state, as
--| in [`InfiniteGraph.aStarFromCorrect`].
theorem InfiniteGraph.aStarFromUnreachable ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat) (queue: Set (Nat, (Nat, v)))
    (best: t) (popped: Option ((Nat, (Nat, v)), Set (Nat, (Nat, v))))
    (found: queue.popMin = popped)
    (invariant: InfiniteGraph.AStarState graph costs sources (vertex cost => Unit) heuristic goal queue best):
    InfiniteGraph.AStarNoGoal graph sources goal (graph.aStarFrom costs heuristic goal expansions best popped)
    decreasing (expansions, queue.size)
:=
  rewrite InfiniteGraph.aStarFrom.unfold graph costs heuristic goal expansions best popped then
    match popped with
      | None => returned source path finish member walked =>
        let (_, sourcesBound, _) := invariant
        InfiniteGraph.aStarEmptyNoGoal graph costs sources
          (vertex cost => Unit)
          heuristic
          goal
          queue
          best
          (Set.popMinNone queue found)
          invariant
          source
          0
          (sourcesBound source member)
          path
          finish
          walked
      | Some ((key, (cost, vertex)), rest) =>
        let (least, restIs) := Set.popMinSome queue (key, (cost, vertex)) rest found
        match isGoal: goal vertex with
          | True => returned => (InfiniteGraph.Search.foundNotUnreachable cost returned).impossible
          | False =>
            match current: costs.get best vertex == Some cost with
              | False =>
                InfiniteGraph.aStarFromUnreachable graph costs sources heuristic goal expansions rest best rest.popMin
                    byComputing
                    (rewrite restIs then
                      InfiniteGraph.aStarSkipKeeps graph costs sources
                        (vertex cost => Unit)
                        heuristic
                        goal
                        queue
                        best
                        key
                        cost
                        vertex
                        (DecEq.soundFalse _ _ current)
                        invariant)
                    [decreasing := Nat.LexLess.Second byComputing
                      (Set.sizePopMin queue (key, (cost, vertex)) rest found)]
              | True =>
                match expansions with
                  | Zero => returned => (InfiniteGraph.Search.gaveUpNotUnreachable returned).impossible
                  | Succ fewer =>
                    let relaxed := InfiniteGraph.aStarRelax costs heuristic cost (graph.edges vertex) rest best
                    InfiniteGraph.aStarFromUnreachable graph costs sources heuristic goal fewer relaxed.fst relaxed.snd
                        relaxed.fst.popMin byComputing
                        (rewrite restIs then
                          InfiniteGraph.aStarExpandKeeps graph costs sources
                            (vertex cost => Unit)
                            heuristic
                            goal
                            (vertex cost reached next weight edge => Trivial)
                            queue
                            best
                            key
                            cost
                            vertex
                            least
                            current.read
                            isGoal
                            invariant)

--| `Unreachable` from A* over any cost table: no walk from a source to a goal.
theorem InfiniteGraph.aStarWithUnreachable ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat)
    (returned: graph.aStarWith costs sources heuristic goal expansions = Unreachable):
    ∀ (source: v) (path: List (v, Nat)) (finish: v) => source ∈ sources
      → graph.Walk source path finish
      → goal finish = False :=
  let start := InfiniteGraph.aStarRelax costs heuristic 0 (sources.map (source => (source, 0))) Set.empty costs.empty
  InfiniteGraph.aStarFromUnreachable graph costs sources heuristic goal expansions start.fst start.snd start.fst.popMin
      byComputing
      (InfiniteGraph.aStarStartState graph costs sources heuristic goal (vertex cost => Unit) (source member =>
        Trivial))
      returned

--| When A* returns `Unreachable`, no vertex reachable from the `sources` is
--| a goal, whatever the heuristic: the queue emptied, so every vertex
--| reached was expanded, and none was a goal.
theorem InfiniteGraph.aStarUnreachable ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat)
    (returned: graph.aStar sources heuristic goal expansions = Unreachable)
    (vertex: v) (reachable: graph.Reachable sources vertex):
    goal vertex = False :=
  let (Witness source (Witness path (Both member walked))) := reachable
  InfiniteGraph.aStarWithUnreachable graph Graph.mapCosts sources heuristic goal expansions returned source path vertex
      member walked

-- Giving up

--| Relaxing edges leaves a vertex alone when none of the edges reaches it
--| for less than `best` has: `best` still has it for `known`, and each entry
--| for it in the queue was there before.
theorem InfiniteGraph.aStarRelaxUntouched ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (heuristic: v → Nat) (cost: Nat)
    (edges: List (v, Nat)) (queue: Set (Nat, (Nat, v))) (best: t) (vertex: v) (known: Nat)
    (got: costs.get best vertex = Some known)
    (noLess: ∀ (weight: Nat) => (vertex, weight) ∈ edges → known ≤ cost + weight):
    (costs.get (InfiniteGraph.aStarRelax costs heuristic cost edges queue best).snd vertex = Some known)
      ∧ (∀ (key total: Nat) => (key, (total, vertex)) ∈ (InfiniteGraph.aStarRelax costs heuristic cost edges queue
          best).fst
        → (key, (total, vertex)) ∈ queue) :=
  match edges with
    | [] => Both got (key total there => there)
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | False =>
          InfiniteGraph.aStarRelaxUntouched costs heuristic cost rest queue best vertex known got (other member =>
            noLess other (Inr member))
        | True =>
          match same: vertex == next with
            | True =>
              let equal := same.read
              let less := Graph.improvesTrue costs best next (cost + weight) better known (rewrite <- equal then got)
              let notLess := noLess weight (Inl (rewrite equal))
              Void.impossible (arithmetic)
            | False =>
              let entry := (cost + weight + heuristic next, (cost + weight, next))
              let (stays, kept) :=
                InfiniteGraph.aStarRelaxUntouched costs heuristic cost rest
                  (queue.insert entry)
                  (costs.set best next (cost + weight))
                  vertex
                  known
                  (Eq.trans (costs.getSetOther best next (cost + weight) vertex same.read) got)
                  (other member => noLess other (Inr member))
              Both stays (key total there =>
                match Set.containsInsertElim queue entry (key, (total, vertex)) (kept key total there) with
                  | Inr old => old
                  | Inl sameEntry => Void.impossible (same.read (Eq.cong .snd.snd sameEntry)))

--| What A* with a consistent heuristic keeps about the vertices it has
--| expanded, `expanded`, beside `InfiniteGraph.AStarState`: every queued key
--| is at least `floor`, the last key expanded; the expanded vertices are
--| different and reachable; and each one is in `best` for a cost that, plus
--| its heuristic, is at most `floor`, with no queue entry for it at that
--| cost. Keys popped never go down, so no edge can lower an expanded
--| vertex's cost, and no entry for it is ever current again: it is never
--| expanded twice. This lives only in proofs: the search keeps no list.
def InfiniteGraph.AStarExpanded [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t) (sources: List v)
    (heuristic: v → Nat) (queue: Set (Nat, (Nat, v))) (best: t) (floor: Nat) (expanded: List v):
    Prop :=
  (∀ (key cost: Nat) (vertex: v) => (key, (cost, vertex)) ∈ queue → floor ≤ key)
    ∧ ((List.Distinct expanded)
      ∧ (∀ (vertex ∈ expanded) => (graph.Reachable sources vertex)
        ∧ (∃ (cost: Nat) => (costs.get best vertex = Some cost)
          ∧ (cost + heuristic vertex ≤ floor)
          ∧ (∀ (key other: Nat) => (key, (other, vertex)) ∈ queue → other ≠ cost))))

--| The vertex of the least queue entry, when `best` has it for the entry's
--| cost, has not been expanded yet.
theorem InfiniteGraph.aStarPoppedNew ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (queue: Set (Nat, (Nat, v))) (best: t) (floor: Nat) (expanded: List v)
    (key cost: Nat) (vertex: v)
    (least: queue.min = Some (key, (cost, vertex)))
    (current: costs.get best vertex = Some cost)
    (ghost: InfiniteGraph.AStarExpanded graph costs sources heuristic queue best floor expanded):
    vertex ∉ expanded
  | member =>
    let (_, _, each) := ghost
    let (_, known, got, _, stale) := each vertex member
    let sameCost: cost = known := Option.someInjective (Eq.trans current.flipped got)
    stale key cost (Set.containsMin queue (key, (cost, vertex)) least) sameCost

--| Dropping a queue entry keeps what A* knows about its expanded vertices.
theorem InfiniteGraph.aStarSkipExpanded ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (queue: Set (Nat, (Nat, v))) (best: t) (floor: Nat)
    (expanded: List v) (entry: (Nat, (Nat, v)))
    (ghost: InfiniteGraph.AStarExpanded graph costs sources heuristic queue best floor expanded):
    InfiniteGraph.AStarExpanded graph costs sources heuristic (queue.remove entry) best floor expanded :=
  let (above, distinct, each) := ghost
  (
    (key cost vertex there => above key cost vertex (Set.containsOfRemove queue entry _ there)),
    distinct,
    (vertex member =>
      let (reached, known, got, low, stale) := each vertex member
      (reached, known, got, low, (key other there => stale key other (Set.containsOfRemove queue entry _ there))))
  )

--| Expanding the popped vertex, with a consistent heuristic, adds it to the
--| expanded vertices and raises the floor to its key. Each edge out of it
--| queues a key no lower, since the heuristic drops by at most the edge's
--| cost; so no edge reaches an expanded vertex for less than `best` has,
--| and relaxing leaves those vertices alone
--| ([`InfiniteGraph.aStarRelaxUntouched`]). The popped entry itself is gone
--| from the queue, and any other entry for its vertex has another cost.
theorem InfiniteGraph.aStarExpandExpanded ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool) (consistent: graph.Consistent heuristic goal)
    (queue: Set (Nat, (Nat, v))) (best: t) (floor: Nat) (expanded: List v) (key cost: Nat) (vertex: v)
    (least: queue.min = Some (key, (cost, vertex)))
    (current: costs.get best vertex = Some cost)
    (invariant: InfiniteGraph.AStarState graph costs sources
      (vertex cost => graph.Reachable sources vertex)
      heuristic
      goal
      queue
      best)
    (ghost: InfiniteGraph.AStarExpanded graph costs sources heuristic queue best floor expanded):
    InfiniteGraph.AStarExpanded graph costs sources heuristic
      (InfiniteGraph.aStarRelax costs heuristic cost (graph.edges vertex) (queue.remove (key, (cost, vertex))) best).fst
      (InfiniteGraph.aStarRelax costs heuristic cost (graph.edges vertex) (queue.remove (key, (cost, vertex))) best).snd
      key
      [vertex, ..expanded] :=
  let (queuedReach, _, _) := invariant
  let (above, distinct, each) := ghost
  let (dropsByEdges, _) := consistent
  let popped := (key, (cost, vertex))
  let rest := queue.remove popped
  let edges := graph.edges vertex
  let there := Set.containsMin queue popped least
  let (sameKey, reached) := queuedReach key cost vertex there
  let untouched :=
    (other: v) (known: Nat) (got: costs.get best other = Some known) (low: known + heuristic other ≤ key) =>
      InfiniteGraph.aStarRelaxUntouched costs heuristic cost edges rest best other known got (weight edge =>
        arithmetic [dropsByEdges vertex other weight edge])
  (
    (otherKey otherCost other inRelaxed =>
      match InfiniteGraph.aStarRelaxAdded costs heuristic cost edges rest best otherKey otherCost other inRelaxed with
        | Inl inRest =>
          Graph.minLeast queue key
            (cost, vertex)
            least
            otherKey
            (otherCost, other)
            (Set.containsOfRemove queue popped _ inRest)
        | Inr (Witness weight (Both edge (Both sameCost sameOtherKey))) =>
          arithmetic [dropsByEdges vertex other weight edge]),
    Both
      (InfiniteGraph.aStarPoppedNew graph costs sources heuristic queue best floor expanded key cost vertex least
          current ghost)
      distinct,
    (other member =>
      match member with
        | Inl isVertex =>
          rewrite <- isVertex then
            let (stays, kept) := untouched vertex cost current (arithmetic)
            (
              reached,
              cost,
              stays,
              arithmetic,
              (otherKey otherCost inRelaxed sameCost =>
                let inRest := kept otherKey otherCost inRelaxed
                let (otherSameKey, _) :=
                  queuedReach otherKey otherCost vertex (Set.containsOfRemove queue popped _ inRest)
                let isPopped: (otherKey, (otherCost, vertex)) = popped := rewrite otherSameKey, sameCost, sameKey
                rewrite isPopped at inRest then
                  Bool.falseNotTrue (Eq.trans (Set.containsRemove queue popped).flipped inRest))
            )
        | Inr old =>
          let (reachedOld, known, got, low, stale) := each other old
          let floorLow := above key cost vertex there
          let (stays, kept) := untouched other known got (arithmetic)
          (
            reachedOld,
            known,
            stays,
            arithmetic,
            (otherKey otherCost inRelaxed =>
              stale otherKey otherCost (Set.containsOfRemove queue popped _ (kept otherKey otherCost inRelaxed)))
          ))
  )

--| What `GaveUp` says, with a consistent heuristic: more different
--| reachable vertices than `expansions` and `before` together were expanded.
def InfiniteGraph.AStarPassed (graph: InfiniteGraph v) (sources: List v)
    (expansions before: Nat) (result: InfiniteGraph.Search Nat):
    Prop :=
  result = GaveUp
    → ∃ (expanded: List v) => (List.Distinct expanded)
      ∧ (expansions + before < expanded.length)
      ∧ (∀ (vertex ∈ expanded) => graph.Reachable sources vertex)

--| A* with a consistent heuristic from any search state that ends with
--| `GaveUp` has expanded more different reachable vertices than the
--| `expansions` it had left, beyond the `expanded` ones it started with.
--| The search gives up only on a current entry with no expansions left,
--| whose vertex is new ([`InfiniteGraph.aStarPoppedNew`]); each expansion
--| before that adds a new one ([`InfiniteGraph.aStarExpandExpanded`]).
theorem InfiniteGraph.aStarFromGaveUp ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool) (consistent: graph.Consistent heuristic goal)
    (expansions: Nat) (queue: Set (Nat, (Nat, v))) (best: t) (popped: Option ((Nat, (Nat, v)), Set (Nat, (Nat, v))))
    (found: queue.popMin = popped)
    (floor: Nat) (expanded: List v)
    (invariant: InfiniteGraph.AStarState graph costs sources
      (vertex cost => graph.Reachable sources vertex)
      heuristic
      goal
      queue
      best)
    (ghost: InfiniteGraph.AStarExpanded graph costs sources heuristic queue best floor expanded):
    InfiniteGraph.AStarPassed graph sources expansions expanded.length
      (graph.aStarFrom costs heuristic goal expansions best popped)
    decreasing (expansions, queue.size)
:=
  let reach := (vertex: v) (cost: Nat) => graph.Reachable sources vertex
  let edgesReach :=
    (vertex: v) (cost: Nat) (reached: graph.Reachable sources vertex) (next: v) (weight: Nat)
        (edge: (next, weight) ∈ graph.edges vertex) =>
      InfiniteGraph.reachableEdge graph sources vertex reached next weight edge
  rewrite InfiniteGraph.aStarFrom.unfold graph costs heuristic goal expansions best popped then
    match popped with
      | None => returned => (InfiniteGraph.Search.gaveUpNotUnreachable returned.flipped).impossible
      | Some ((key, (cost, vertex)), rest) =>
        let (least, restIs) := Set.popMinSome queue (key, (cost, vertex)) rest found
        match isGoal: goal vertex with
          | True => returned => (InfiniteGraph.Search.foundNotGaveUp cost returned).impossible
          | False =>
            match current: costs.get best vertex == Some cost with
              | False =>
                InfiniteGraph.aStarFromGaveUp graph costs sources heuristic goal consistent expansions rest best
                    rest.popMin byComputing floor expanded
                    (rewrite restIs then
                      InfiniteGraph.aStarSkipKeeps graph costs sources reach heuristic goal queue best key cost vertex
                        (DecEq.soundFalse _ _ current)
                        invariant)
                    (rewrite restIs then
                      InfiniteGraph.aStarSkipExpanded graph costs sources heuristic queue best floor expanded
                        (key, (cost, vertex))
                        ghost)
                    [decreasing := Nat.LexLess.Second byComputing
                      (Set.sizePopMin queue (key, (cost, vertex)) rest found)]
              | True =>
                match expansions with
                  | Zero => returned =>
                    let (queuedReach, _, _) := invariant
                    let (_, distinct, each) := ghost
                    let (_, reached) := queuedReach key cost vertex (Set.containsMin queue (key, (cost, vertex)) least)
                    (
                      [vertex, ..expanded],
                      Both
                        (InfiniteGraph.aStarPoppedNew graph costs sources heuristic queue best floor expanded key cost
                            vertex least current.read ghost)
                        distinct,
                      arithmetic,
                      (member inExpanded =>
                        match inExpanded with
                          | Inl isVertex => rewrite <- isVertex then reached
                          | Inr old => (each member old).left)
                    )
                  | Succ fewer =>
                    let relaxed := InfiniteGraph.aStarRelax costs heuristic cost (graph.edges vertex) rest best
                    returned =>
                      let (more, distinct, longer, reachable) :=
                        InfiniteGraph.aStarFromGaveUp graph costs sources heuristic goal consistent fewer relaxed.fst
                            relaxed.snd relaxed.fst.popMin byComputing key
                            [vertex, ..expanded]
                            (rewrite restIs then
                              InfiniteGraph.aStarExpandKeeps graph costs sources reach heuristic goal edgesReach queue
                                  best key cost vertex least current.read isGoal invariant)
                            (rewrite restIs then
                              InfiniteGraph.aStarExpandExpanded graph costs sources heuristic goal consistent queue best
                                  floor expanded key cost vertex least current.read invariant ghost)
                            returned
                      (more, distinct, arithmetic, reachable)

--| `GaveUp` from A* over any cost table, with a consistent heuristic: more
--| than `expansions` different reachable vertices were expanded.
theorem InfiniteGraph.aStarWithGaveUp ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool)
    (expansions: Nat) (consistent: graph.Consistent heuristic goal)
    (returned: graph.aStarWith costs sources heuristic goal expansions = GaveUp):
    ∃ (expanded: List v) => (List.Distinct expanded)
      ∧ (expansions < expanded.length)
      ∧ (∀ (vertex ∈ expanded) => graph.Reachable sources vertex) :=
  let start := InfiniteGraph.aStarRelax costs heuristic 0 (sources.map (source => (source, 0))) Set.empty costs.empty
  let (expanded, distinct, longer, reachable) :=
    InfiniteGraph.aStarFromGaveUp graph costs sources heuristic goal consistent expansions start.fst start.snd
        start.fst.popMin byComputing 0 []
        (InfiniteGraph.aStarStartState graph costs sources heuristic goal
          (vertex cost => graph.Reachable sources vertex)
          (source member => InfiniteGraph.reachableSource graph sources source member))
        ((key cost vertex there => Nat.zeroLe key), Trivial, (vertex member => member.impossible))
        returned
  (expanded, distinct, arithmetic, reachable)

--| When A* with a consistent heuristic returns `GaveUp`, more than
--| `expansions` different vertices are reachable from the `sources`: a
--| consistent search expands each vertex at most once, so the vertices it
--| expanded are that many. This is `InfiniteGraph.reachableAtMostNone`'s
--| answer for A*. An admissible heuristic that is not consistent is not
--| enough: A* may then expand a vertex again each time it finds it for less.
theorem InfiniteGraph.aStarGaveUp ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (expansions: Nat) (consistent: graph.Consistent heuristic goal)
    (returned: graph.aStar sources heuristic goal expansions = GaveUp):
    ∃ (expanded: List v) => (List.Distinct expanded)
      ∧ (expansions < expanded.length)
      ∧ (∀ (vertex ∈ expanded) => graph.Reachable sources vertex) :=
  InfiniteGraph.aStarWithGaveUp graph Graph.mapCosts sources heuristic goal expansions consistent returned

--| A* with a consistent heuristic never gives up when at most `vertices`
--| vertices are reachable and it may expand at least that many: giving up
--| would mean more were reachable ([`InfiniteGraph.aStarGaveUp`]). So a
--| caller who proves its state space has at most `vertices` states passes
--| that as `expansions`, and gets `Found` or `Unreachable`.
theorem InfiniteGraph.aStarOfBound ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (vertices expansions: Nat)
    (consistent: graph.Consistent heuristic goal) (bounded: graph.Bounded sources vertices)
    (enough: vertices ≤ expansions):
    graph.aStar sources heuristic goal expansions ≠ GaveUp
  | returned =>
    let (expanded, distinct, longer, reachable) :=
      InfiniteGraph.aStarGaveUp graph sources heuristic goal expansions consistent returned
    let fits := bounded expanded distinct reachable
    Void.impossible (arithmetic)

--| On a 3 by 3 grid that wraps around, at most 9 vertices are reachable:
--| both coordinates stay below 3 along every edge, and at most 3 times 3
--| pairs have them so.
theorem InfiniteGraph.aStarBoundedExample: (InfiniteGraph.fromNeighbours ((x, y) =>
      [((x + 1) % 3, y), (x, (y + 1) % 3)])).Bounded
      [(0, 0)]
      9 :=
  let neighbours := (x, y) => [((x + 1) % 3, y), (x, (y + 1) % 3)]
  let below := (n: Nat) (small: n < 3) => List.memRangeOf n 0 3 (Both (Nat.zeroLe n) small)
  let fewCoordinates: List.AtMost (n => n < 3) 3 :=
    List.atMostWeaken (n => n < 3) (n => n ∈ 0 ..< 3) 3 3 (List.atMostMem (0 ..< 3)) below (Nat.leRefl 3)
  InfiniteGraph.boundedOfInvariant
    (InfiniteGraph.fromNeighbours neighbours)
    [(0, 0)]
    (pair => (pair.fst < 3) ∧ pair.snd < 3)
    9
    (source member =>
      match member with
        | Inl same => rewrite <- same then Both byComputing byComputing
        | Inr none => none.impossible)
    (vertex inside next weight edge =>
      let (Both member _) := (InfiniteGraph.walkFromNeighbours neighbours vertex next weight).forward edge
      match vertex, inside with
        | (x, y), (Both smallX smallY) =>
          match member with
            | Inl same => rewrite <- same then Both (Nat.modLt (x + 1) 3) smallY
            | Inr (Inl same) => rewrite <- same then Both smallX (Nat.modLt (y + 1) 3)
            | Inr (Inr none) => none.impossible)
    (List.atMostPairs (n => n < 3) (n => n < 3) 3 3 fewCoordinates fewCoordinates)

--| A* on that grid, with the heuristic 0 (consistent: it is Dijkstra's
--| search) and 9 expansions, never gives up, whatever the target.
theorem InfiniteGraph.aStarOfBoundExample ∀ (target: (Nat, Nat)):
    (InfiniteGraph.fromNeighbours ((x, y) => [((x + 1) % 3, y), (x, (y + 1) % 3)])).aStarTo [(0, 0)] (_ => 0) target 9
      ≠ GaveUp :=
  InfiniteGraph.aStarOfBound
    (InfiniteGraph.fromNeighbours ((x, y) => [((x + 1) % 3, y), (x, (y + 1) % 3)]))
    [(0, 0)]
    (_ => 0)
    (vertex => vertex == target)
    9
    9
    (Both (vertex next weight edge => Nat.zeroLe (weight + 0)) (vertex atGoal => byComputing))
    InfiniteGraph.aStarBoundedExample
    (Nat.leRefl 9)

-- The total search

--| The heuristic that is 0 everywhere is consistent, whatever the goals:
--| nothing drops below 0, and it is already 0 at the goals. A* with it is
--| Dijkstra's search.
theorem InfiniteGraph.consistentZero ∀ (graph: InfiniteGraph v) (goal: v → Bool): graph.Consistent (_ => 0) goal :=
  Both (vertex next weight edge => Nat.zeroLe (weight + 0)) (vertex atGoal => byComputing)

--| A* on a graph with at most `vertices` reachable vertices, given a
--| consistent heuristic: the least cost of a walk from one of the `sources`
--| to a goal, and `None` when no goal is reachable
--| ([`InfiniteGraph.aStarBoundedSpec`] and [`InfiniteGraph.aStarBoundedNone`]).
--| Unlike [`InfiniteGraph.aStar`] it has no way to give up: the two proofs
--| rule it out ([`InfiniteGraph.aStarOfBound`]), so its `None` always means
--| "no goal", and a caller has no `GaveUp` to handle. It is `aStar` with
--| `expansions := vertices`, and the proofs are erased, so a program that
--| runs it does exactly what `aStar` does, plus one `match` on the result.
--| `bounded` is built with [`InfiniteGraph.boundedOfListed`] or
--| [`InfiniteGraph.boundedOfInvariant`].
def InfiniteGraph.aStarBounded [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (vertices: Nat)
    (consistent: graph.Consistent heuristic goal) (bounded: graph.Bounded sources vertices):
    Option Nat :=
  (graph.aStar sources heuristic goal vertices).toOption
    (InfiniteGraph.aStarOfBound graph sources heuristic goal vertices vertices consistent bounded (Nat.leRefl vertices))

--| [`InfiniteGraph.aStarBounded`] to one `target` vertex: the least cost of
--| a walk from one of the `sources` to it, and `None` when it is not
--| reachable. [`InfiniteGraph.aStarBoundedToSpec`] says it is the least.
def InfiniteGraph.aStarBoundedTo [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (target: v) (vertices: Nat)
    (consistent: graph.Consistent heuristic (vertex => vertex == target)) (bounded: graph.Bounded sources vertices):
    Option Nat :=
  graph.aStarBounded sources heuristic (vertex => vertex == target) vertices consistent bounded

--| When [`InfiniteGraph.aStarBounded`] returns `Some cost`, `cost` is the
--| least cost of a walk from a source to a goal. Conversely, when `cost` is
--| that least cost, it returns `Some cost`: it can't give up, and it can't
--| find no goal when a walk reaches one.
theorem InfiniteGraph.aStarBoundedSpec ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (vertices: Nat) (consistent: graph.Consistent heuristic goal)
    (bounded: graph.Bounded sources vertices) (cost: Nat):
    (graph.aStarBounded sources heuristic goal vertices consistent bounded = Some cost)
      ↔ graph.LeastCost sources goal cost :=
  let never :=
    InfiniteGraph.aStarOfBound graph sources heuristic goal vertices vertices consistent bounded (Nat.leRefl vertices)
  {
    forward = same =>
      InfiniteGraph.aStarShortest graph sources heuristic goal vertices cost consistent
        ((InfiniteGraph.Search.toOptionSome (graph.aStar sources heuristic goal vertices) never cost).forward same),
    backward = least =>
      let (reaches, below) := least
      match InfiniteGraph.Search.foundOrUnreachable (graph.aStar sources heuristic goal vertices) never with
        | Inl (Witness found returned) =>
          let (foundReaches, foundBelow) :=
            InfiniteGraph.aStarShortest graph sources heuristic goal vertices found consistent returned
          let (Witness source (Witness path (Witness finish (Both member (Both walked (Both atGoal costs)))))) :=
            foundReaches
          let (Witness source2 (Witness path2 (Witness finish2 (Both member2 (Both walked2 (Both atGoal2 costs2)))))) :=
            reaches
          let same: found = cost :=
            Nat.leAntisym found cost
              (rewrite Eq.flipped costs2 then foundBelow source2 path2 finish2 member2 walked2 atGoal2)
              (rewrite Eq.flipped costs then below source path finish member walked atGoal)
          rewrite returned, same
        | Inr returned =>
          let (Witness source (Witness path (Witness finish (Both member (Both walked (Both atGoal costs)))))) :=
            reaches
          Void.impossible
            (Bool.falseNotTrue
              (Eq.trans
                (Eq.flipped
                  (InfiniteGraph.aStarUnreachable graph sources heuristic goal vertices returned finish
                    (Witness source (Witness path (Both member walked)))))
                atGoal))
  }

--| When [`InfiniteGraph.aStarBounded`] returns `None`, no vertex reachable
--| from the `sources` is a goal.
theorem InfiniteGraph.aStarBoundedNone ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (vertices: Nat)
    (consistent: graph.Consistent heuristic goal) (bounded: graph.Bounded sources vertices)
    (none: graph.aStarBounded sources heuristic goal vertices consistent bounded = None)
    (vertex: v) (reachable: graph.Reachable sources vertex):
    goal vertex = False :=
  match returned: graph.aStar sources heuristic goal vertices with
    | Unreachable => InfiniteGraph.aStarUnreachable graph sources heuristic goal vertices returned vertex reachable
    | GaveUp =>
      (InfiniteGraph.aStarOfBound graph sources heuristic goal vertices vertices consistent bounded
        (Nat.leRefl vertices)
        returned).impossible

--| With a consistent heuristic, a cost [`InfiniteGraph.aStarBoundedTo`]
--| returns is the least cost of a walk from a source to `target`, and the
--| least cost is what it returns.
theorem InfiniteGraph.aStarBoundedToSpec ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (target: v) (vertices: Nat)
    (consistent: graph.Consistent heuristic (vertex => vertex == target))
    (bounded: graph.Bounded sources vertices) (cost: Nat):
    (graph.aStarBoundedTo sources heuristic target vertices consistent bounded = Some cost)
      ↔ graph.LeastCost sources (vertex => vertex == target) cost :=
  InfiniteGraph.aStarBoundedSpec graph sources heuristic (vertex => vertex == target) vertices consistent bounded cost

test "InfiniteGraph.aStarBoundedTo takes the bound's proof" :=
  -- `InfiniteGraph.aStarBoundedExample` proves at most 9 vertices are reachable.
  let grid := InfiniteGraph.fromNeighbours ((x, y) => [((x + 1) % 3, y), (x, (y + 1) % 3)])
  grid.aStarBoundedTo [(0, 0)] (_ => 0) (2, 2) 9 (InfiniteGraph.consistentZero grid _) InfiniteGraph.aStarBoundedExample
    == Some 4
    ∧ grid.aStarBoundedTo
      [(0, 0)]
      (_ => 0)
      (1, 0)
      9
      (InfiniteGraph.consistentZero grid _)
      InfiniteGraph.aStarBoundedExample
      == Some 1
    ∧ grid.aStarBoundedTo
      [(0, 0)]
      (_ => 0)
      (5, 5)
      9
      (InfiniteGraph.consistentZero grid _)
      InfiniteGraph.aStarBoundedExample
      == None
    ∧ grid.aStarBounded
      [(0, 0)]
      (_ => 0)
      ((x, _) => x == 1)
      9
      (InfiniteGraph.consistentZero grid _)
      InfiniteGraph.aStarBoundedExample
      == Some 1

test "InfiniteGraph.reachableBounded takes the bound's proof" :=
  -- `InfiniteGraph.aStarBoundedExample` proves at most 9 vertices are reachable.
  let grid := InfiniteGraph.fromNeighbours ((x, y) => [((x + 1) % 3, y), (x, (y + 1) % 3)])
  let reached := grid.reachableBounded [(0, 0)] 9 InfiniteGraph.aStarBoundedExample
  reached.size == 9 ∧ reached.contains (2, 1) ∧ !reached.contains (3, 0)

test "InfiniteGraph.aStar within a proved bound finds or rules out" :=
  -- `InfiniteGraph.aStarOfBoundExample` proves 9 expansions never give up here.
  let grid := InfiniteGraph.fromNeighbours ((x, y) => [((x + 1) % 3, y), (x, (y + 1) % 3)])
  grid.aStarTo [(0, 0)] (heuristic := _ => 0) (2, 2) (expansions := 9) == Found 4
    ∧ grid.aStarTo [(0, 0)] (heuristic := _ => 0) (1, 0) (expansions := 9) == Found 1
    ∧ grid.aStarTo [(0, 0)] (heuristic := _ => 0) (5, 5) (expansions := 9) == Unreachable

-- The path

--| A search with its value changed by `f`; `Unreachable` and `GaveUp` stay.
def InfiniteGraph.Search.map (search: InfiniteGraph.Search a) (f: a → b): InfiniteGraph.Search b := match search with
  | Found value => Found (f value)
  | Unreachable => Unreachable
  | GaveUp => GaveUp

--| `InfiniteGraph.aStarRelax` that also keeps a trail for each vertex it
--| queues: `trailOf next weight` is the trail of the vertex an edge `(next,
--| weight)` reaches, taken when the edge improves on `best`, so a vertex's
--| trail is always the one of the cost `best` has for it. A trail is a source
--| and the steps from it, last step first, so extending one is a cons and
--| trails share their tails, as parent pointers would.
@[tailrec]
def InfiniteGraph.aStarPathRelax [auto ord: Ord v] (costs: Graph.Costs v t) (heuristic: v → Nat)
    (cost: Nat) (trailOf: v → Nat → (v, List (v, Nat))):
    (edges: List (v, Nat))
      → (queue: Set (Nat, (Nat, v)))
      → (best: t)
      → (trails: Map v (v, List (v, Nat)))
      → (Set (Nat, (Nat, v)), t, Map v (v, List (v, Nat)))
  | [], queue, best, trails => (queue, best, trails)
  | [(next, weight), ..rest], queue, best, trails =>
    if Graph.improves costs best next (cost + weight) then
      InfiniteGraph.aStarPathRelax costs heuristic cost trailOf rest
        (queue.insert (cost + weight + heuristic next, (cost + weight, next)))
        (costs.set best next (cost + weight))
        (trails.insert next (trailOf next weight))
    else InfiniteGraph.aStarPathRelax costs heuristic cost trailOf rest queue best trails

--| The trail `trails` has for a vertex; a vertex without one is a source
--| reached by no steps (the search never asks for one it has not got).
def InfiniteGraph.aStarTrail [auto ord: Ord v] (trails: Map v (v, List (v, Nat))) (vertex: v): (v, List (v, Nat)) :=
  match trails.get vertex with
    | Some trail => trail
    | None => (vertex, [])

--| [`InfiniteGraph.aStarFrom`] that also returns the path of the goal it
--| pops. `trails` has the trail of each vertex `best` has, and a popped
--| goal's trail is the path: its source, then the vertices of the steps.
--| The queue, `best` and the expansions are those of `aStarFrom` step for
--| step ([`InfiniteGraph.aStarPathFromAgrees`]).
@[tailrec]
def InfiniteGraph.aStarPathFrom [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t) (heuristic: v → Nat)
    (goal: v → Bool) (expansions: Nat) (best: t)
    (trails: Map v (v, List (v, Nat))) (popped: Option ((Nat, (Nat, v)), Set (Nat, (Nat, v)))):
    InfiniteGraph.Search (List v, Nat)
    decreasing (expansions, Graph.poppedSize popped)
:=
  match popped with
    | None => Unreachable
    | Some ((_, (cost, vertex)), rest) =>
      if goal vertex then
        let here := InfiniteGraph.aStarTrail trails vertex
        Found ([here.fst, ..here.snd.reverse.map Pair.fst], cost)
      else if costs.get best vertex == Some cost then
        match expansions with
          | Zero => GaveUp
          | Succ fewer =>
            let here := InfiniteGraph.aStarTrail trails vertex
            let relaxed :=
              InfiniteGraph.aStarPathRelax costs heuristic cost
                (onto weight => (here.fst, [(onto, weight), ..here.snd]))
                (graph.edges vertex)
                rest
                best
                trails
            graph.aStarPathFrom costs heuristic goal fewer relaxed.snd.fst relaxed.snd.snd relaxed.fst.popMin
      else
        graph.aStarPathFrom costs heuristic goal expansions best trails rest.popMin
          [decreasing := Nat.LexLess.Second byComputing (arithmetic [Graph.poppedSizeAtMost rest])]

--| [`InfiniteGraph.aStarPath`] with its costs in tables of `costs`.
def InfiniteGraph.aStarPathWith [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat):
    InfiniteGraph.Search (List v, Nat) :=
  let start :=
    InfiniteGraph.aStarPathRelax costs heuristic 0
      (source _ => (source, []))
      (sources.map (source => (source, 0)))
      Set.empty
      costs.empty
      Map.empty
  graph.aStarPathFrom costs heuristic goal expansions start.snd.fst start.snd.snd start.fst.popMin

--| [`InfiniteGraph.aStar`] that also returns a path: `Found (path, cost)`
--| where `path` lists the vertices of a cheapest walk found, from a source
--| to a goal, and `cost` is what `aStar` returns. It does what `aStar` does,
--| and `Unreachable` and `GaveUp` come exactly when `aStar`'s do
--| ([`InfiniteGraph.aStarPathAgrees`]). The path is a walk in the graph
--| costing `cost` ([`InfiniteGraph.aStarPathSound`]), the least cost with a
--| consistent heuristic ([`InfiniteGraph.aStarPathShortest`]).
--|
--| Each vertex keeps the steps that reached it for the cost it is queued at,
--| last step first, so a step costs one cons and the path is read off the
--| popped goal, with no walk back through parents.
def InfiniteGraph.aStarPath [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (expansions: Nat):
    InfiniteGraph.Search (List v, Nat) :=
  graph.aStarPathWith Graph.mapCosts sources heuristic goal expansions

--| [`InfiniteGraph.aStarPath`] to one `target` vertex.
def InfiniteGraph.aStarPathTo [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (target: v) (expansions: Nat):
    InfiniteGraph.Search (List v, Nat) :=
  graph.aStarPath sources heuristic (vertex => vertex == target) expansions

--| The path relaxing queues and keeps is that of `aStarRelax`: the same queue
--| and the same costs.
theorem InfiniteGraph.aStarPathRelaxAgrees ∀ [auto ord: Ord v] (costs: Graph.Costs v t) (heuristic: v → Nat) (cost: Nat)
    (trailOf: v → Nat → (v, List (v, Nat))) (edges: List (v, Nat)) (queue: Set (Nat, (Nat, v)))
    (best: t) (trails: Map v (v, List (v, Nat))):
    (
      (InfiniteGraph.aStarPathRelax costs heuristic cost trailOf edges queue best trails).fst,
      (InfiniteGraph.aStarPathRelax costs heuristic cost trailOf edges queue best trails).snd.fst
    )
      = InfiniteGraph.aStarRelax costs heuristic cost edges queue best :=
  match edges with
    | [] => byComputing
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | True =>
          InfiniteGraph.aStarPathRelaxAgrees costs heuristic cost trailOf rest
            (queue.insert (cost + weight + heuristic next, (cost + weight, next)))
            (costs.set best next (cost + weight))
            (trails.insert next (trailOf next weight))
        | False => InfiniteGraph.aStarPathRelaxAgrees costs heuristic cost trailOf rest queue best trails

--| A* with paths takes the search's steps: the same answer, with the path
--| dropped.
theorem InfiniteGraph.aStarPathFromAgrees ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat) (queue: Set (Nat, (Nat, v))) (best: t)
    (trails: Map v (v, List (v, Nat))) (popped: Option ((Nat, (Nat, v)), Set (Nat, (Nat, v))))
    (found: queue.popMin = popped):
    (graph.aStarPathFrom costs heuristic goal expansions best trails popped).map Pair.snd
      = graph.aStarFrom costs heuristic goal expansions best popped
    decreasing (expansions, queue.size)
:=
  rewrite InfiniteGraph.aStarPathFrom.unfold graph costs heuristic goal expansions best trails popped,
      InfiniteGraph.aStarFrom.unfold graph costs heuristic goal expansions best popped then
    match popped with
      | None => byComputing
      | Some ((key, (cost, vertex)), rest) =>
        let (least, restIs) := Set.popMinSome queue (key, (cost, vertex)) rest found
        match isGoal: goal vertex with
          | True => byComputing
          | False =>
            match current: costs.get best vertex == Some cost with
              | False =>
                InfiniteGraph.aStarPathFromAgrees graph costs heuristic goal expansions rest best trails rest.popMin
                    byComputing
                    [decreasing := Nat.LexLess.Second byComputing
                      (Set.sizePopMin queue (key, (cost, vertex)) rest found)]
              | True =>
                match expansions with
                  | Zero => byComputing
                  | Succ fewer =>
                    let here := InfiniteGraph.aStarTrail trails vertex
                    let trailOf := (onto weight => (here.fst, [(onto, weight), ..here.snd]))
                    let relaxed :=
                      InfiniteGraph.aStarPathRelax costs heuristic cost trailOf (graph.edges vertex) rest best trails
                    let same :=
                      InfiniteGraph.aStarPathRelaxAgrees costs heuristic cost trailOf
                        (graph.edges vertex)
                        rest
                        best
                        trails
                    let next :=
                      InfiniteGraph.aStarPathFromAgrees graph costs heuristic goal fewer relaxed.fst relaxed.snd.fst
                          relaxed.snd.snd relaxed.fst.popMin byComputing
                    rewrite <- Eq.cong Pair.fst same, <- Eq.cong Pair.snd same then next

--| A trail is good for a `vertex` reached for `cost`: it starts at a source,
--| and its steps, put in order, are a walk from there to the vertex that
--| costs `cost`.
def InfiniteGraph.AStarTrailGood (graph: InfiniteGraph v) (sources: List v) (vertex: v)
    (cost: Nat) (trail: (v, List (v, Nat))):
    Prop :=
  (trail.fst ∈ sources) ∧ (graph.Walk trail.fst trail.snd.reverse vertex) ∧ (Graph.cost trail.snd.reverse = cost)

--| One more step on a good trail keeps it good.
theorem InfiniteGraph.aStarTrailExtend ∀ (graph: InfiniteGraph v) (sources: List v) (vertex: v) (cost: Nat)
    (trail: (v, List (v, Nat))) (good: graph.AStarTrailGood sources vertex cost trail) (next: v) (weight: Nat)
    (edge: (next, weight) ∈ graph.edges vertex):
    graph.AStarTrailGood sources next (cost + weight) (trail.fst, [(next, weight), ..trail.snd]) :=
  let (member, walked, costs) := good
  (
    member,
    (rewrite List.reverseCons (next, weight) trail.snd then
      InfiniteGraph.walkSnoc graph trail.fst trail.snd.reverse vertex walked next weight edge),
    (rewrite List.reverseCons (next, weight) trail.snd,
        Graph.costAppend trail.snd.reverse [(next, weight)],
        Graph.costCons next weight [],
        Graph.costNil [v := v],
        costs then
      arithmetic)
  )

--| Relaxing edges keeps each vertex's trail good for the cost `best` has for
--| it, when the trail of each edge's vertex is good for `cost` plus the
--| edge's.
theorem InfiniteGraph.aStarPathRelaxTrails ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (cost: Nat) (trailOf: v → Nat → (v, List (v, Nat))) (edges: List (v, Nat))
    (queue: Set (Nat, (Nat, v))) (best: t) (trails: Map v (v, List (v, Nat)))
    (made: ∀ (next: v) (weight: Nat) => (next, weight) ∈ edges
      → graph.AStarTrailGood sources next (cost + weight) (trailOf next weight))
    (before: ∀ (vertex: v) (found: Nat) => costs.get best vertex = Some found
      → ∃ (trail: (v, List (v, Nat))) => (trails.get vertex = Some trail)
        ∧ graph.AStarTrailGood sources vertex found trail):
    ∀ (vertex: v) (found: Nat) => costs.get
      (InfiniteGraph.aStarPathRelax costs heuristic cost trailOf edges queue best trails).snd.fst
      vertex
      = Some found
      → ∃ (trail: (v, List (v, Nat))) =>
        ((InfiniteGraph.aStarPathRelax costs heuristic cost trailOf edges queue best trails).snd.snd.get vertex
          = Some trail)
          ∧ graph.AStarTrailGood sources vertex found trail :=
  match edges with
    | [] => before
    | [(next, weight), ..rest] =>
      match better: Graph.improves costs best next (cost + weight) with
        | False =>
          InfiniteGraph.aStarPathRelaxTrails graph costs sources heuristic cost trailOf rest queue best trails
            (other otherWeight member => made other otherWeight (Inr member))
            before
        | True =>
          InfiniteGraph.aStarPathRelaxTrails graph costs sources heuristic cost trailOf rest
            (queue.insert (cost + weight + heuristic next, (cost + weight, next)))
            (costs.set best next (cost + weight))
            (trails.insert next (trailOf next weight))
            (other otherWeight member => made other otherWeight (Inr member))
            (vertex found got =>
              match same: vertex == next with
                | True =>
                  let equal := same.read
                  let total: found = cost + weight :=
                    Option.someInjective
                      (Eq.trans got.flipped (rewrite equal then costs.getSet best next (cost + weight)))
                  Witness
                    (trailOf next weight)
                    (Both
                      (rewrite equal then Map.getInsert next (trailOf next weight) trails)
                      (rewrite equal, total then made next weight (Inl byComputing)))
                | False =>
                  let unchanged := Eq.trans (costs.getSetOther best next (cost + weight) vertex same.read).flipped got
                  let (Witness trail (Both there good)) := before vertex found unchanged
                  Witness trail
                    (Both
                      (Eq.trans (Map.getInsertOther next (trailOf next weight) vertex same.read trails) there)
                      good))

--| The state of A* with paths: the state of `aStarFrom`, each vertex `best`
--| has has a good trail for its cost, and each queued entry has `best`
--| holding its vertex for no more than its cost.
def InfiniteGraph.AStarPathState [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (queue: Set (Nat, (Nat, v))) (best: t) (trails: Map v (v, List (v, Nat))):
    Prop :=
  InfiniteGraph.AStarState graph costs sources (vertex cost => Unit) heuristic goal queue best
    ∧ (∀ (vertex: v) (found: Nat) => costs.get best vertex = Some found
      → ∃ (trail: (v, List (v, Nat))) => (trails.get vertex = Some trail)
        ∧ graph.AStarTrailGood sources vertex found trail)
    ∧ (∀ (key cost: Nat) (vertex: v) => (key, (cost, vertex)) ∈ queue → Graph.BoundBy (costs.get best) cost vertex)

--| Dropping a popped entry whose vertex `best` doesn't have for its cost
--| keeps the state of A* with paths.
theorem InfiniteGraph.aStarPathSkipKeeps ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool) (queue: Set (Nat, (Nat, v))) (best: t)
    (trails: Map v (v, List (v, Nat))) (key cost: Nat) (vertex: v)
    (stale: costs.get best vertex ≠ Some cost)
    (invariant: InfiniteGraph.AStarPathState graph costs sources heuristic goal queue best trails):
    InfiniteGraph.AStarPathState graph costs sources heuristic goal (queue.remove (key, (cost, vertex))) best trails :=
  let (state, trailsGood, queueBound) := invariant
  (
    InfiniteGraph.aStarSkipKeeps graph costs sources
      (vertex cost => Unit)
      heuristic
      goal
      queue
      best
      key
      cost
      vertex
      stale
      state,
    trailsGood,
    (otherKey otherCost other there =>
      queueBound otherKey otherCost other (Set.containsOfRemove queue (key, (cost, vertex)) _ there))
  )

--| Expanding the popped vertex, one `best` has for the popped cost, keeps the
--| state of A* with paths: each edge's vertex gets the popped vertex's trail
--| and one more step.
theorem InfiniteGraph.aStarPathExpandKeeps ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool) (queue: Set (Nat, (Nat, v))) (best: t)
    (trails: Map v (v, List (v, Nat))) (key cost: Nat) (vertex: v)
    (least: queue.min = Some (key, (cost, vertex)))
    (current: costs.get best vertex = Some cost)
    (notGoal: goal vertex = False)
    (invariant: InfiniteGraph.AStarPathState graph costs sources heuristic goal queue best trails):
    InfiniteGraph.AStarPathState graph costs sources heuristic goal
      (InfiniteGraph.aStarPathRelax costs heuristic cost
        (onto weight =>
          (
            (InfiniteGraph.aStarTrail trails vertex).fst,
            [(onto, weight), ..(InfiniteGraph.aStarTrail trails vertex).snd]
          ))
        (graph.edges vertex)
        (queue.remove (key, (cost, vertex)))
        best
        trails).fst
      (InfiniteGraph.aStarPathRelax costs heuristic cost
        (onto weight =>
          (
            (InfiniteGraph.aStarTrail trails vertex).fst,
            [(onto, weight), ..(InfiniteGraph.aStarTrail trails vertex).snd]
          ))
        (graph.edges vertex)
        (queue.remove (key, (cost, vertex)))
        best
        trails).snd.fst
      (InfiniteGraph.aStarPathRelax costs heuristic cost
        (onto weight =>
          (
            (InfiniteGraph.aStarTrail trails vertex).fst,
            [(onto, weight), ..(InfiniteGraph.aStarTrail trails vertex).snd]
          ))
        (graph.edges vertex)
        (queue.remove (key, (cost, vertex)))
        best
        trails).snd.snd :=
  let (state, trailsGood, queueBound) := invariant
  let popped := (key, (cost, vertex))
  let rest := queue.remove popped
  let edges := graph.edges vertex
  let (Witness here (Both hereGot hereGood)) := trailsGood vertex cost current
  let hereIs: InfiniteGraph.aStarTrail trails vertex = here := rewrite hereGot
  let trailOf :=
    (onto weight =>
      ((InfiniteGraph.aStarTrail trails vertex).fst, [(onto, weight), ..(InfiniteGraph.aStarTrail trails vertex).snd]))
  let same := InfiniteGraph.aStarPathRelaxAgrees costs heuristic cost trailOf edges rest best trails
  let sameQueue := Eq.cong Pair.fst same
  let sameBest := Eq.cong Pair.snd same
  (
    rewrite sameQueue, sameBest then
      InfiniteGraph.aStarExpandKeeps graph costs sources
        (vertex cost => Unit)
        heuristic
        goal
        (vertex cost reached next weight edge => Trivial)
        queue
        best
        key
        cost
        vertex
        least
        current
        notGoal
        state,
    InfiniteGraph.aStarPathRelaxTrails graph costs sources heuristic cost trailOf edges rest best trails
      (onto weight edge =>
        rewrite hereIs then InfiniteGraph.aStarTrailExtend graph sources vertex cost here hereGood onto weight edge)
      trailsGood,
    (otherKey otherCost other there =>
      rewrite sameQueue at there then
        rewrite sameBest then
          match InfiniteGraph.aStarRelaxAdded costs heuristic cost edges rest best otherKey otherCost other there with
            | Inl inRest =>
              InfiniteGraph.aStarRelaxBound costs heuristic cost edges rest best otherCost other
                (queueBound otherKey otherCost other (Set.containsOfRemove queue popped _ inRest))
            | Inr (Witness weight (Both edge (Both sameCost sameKey))) =>
              rewrite sameCost then
                InfiniteGraph.aStarRelaxCovers costs heuristic cost edges rest best other weight edge)
  )

--| What `Found (path, cost)` says: the steps are a walk from one of the
--| `sources` to a goal that costs `cost`, and `path` is the source and then
--| the vertex each step reaches.
def InfiniteGraph.AStarPathResult (graph: InfiniteGraph v) (sources: List v)
    (goal: v → Bool) (result: InfiniteGraph.Search (List v, Nat)):
    Prop :=
  ∀ (path: List v) (cost: Nat) => result = Found (path, cost)
    → ∃ (source: v) (steps: List (v, Nat)) (finish: v) => (source ∈ sources)
      ∧ (graph.Walk source steps finish)
      ∧ (goal finish)
      ∧ (Graph.cost steps = cost)
      ∧ (path = [source, ..steps.map Pair.fst])

--| A* with paths from any state of it returns what `AStarPathResult` says. A
--| popped goal is the one `best` has for the popped cost, because the least
--| key is no more than the key of the entry its vertex is queued by, so its
--| trail is good for that cost.
theorem InfiniteGraph.aStarPathFromSound ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat) (queue: Set (Nat, (Nat, v))) (best: t)
    (trails: Map v (v, List (v, Nat))) (popped: Option ((Nat, (Nat, v)), Set (Nat, (Nat, v))))
    (found: queue.popMin = popped)
    (invariant: InfiniteGraph.AStarPathState graph costs sources heuristic goal queue best trails):
    InfiniteGraph.AStarPathResult graph sources goal
      (graph.aStarPathFrom costs heuristic goal expansions best trails popped)
    decreasing (expansions, queue.size)
:=
  rewrite InfiniteGraph.aStarPathFrom.unfold graph costs heuristic goal expansions best trails popped then
    match popped with
      | None => path cost none => (InfiniteGraph.Search.unreachableNotFound (path, cost) none).impossible
      | Some ((key, (cost, vertex)), rest) =>
        let (least, restIs) := Set.popMinSome queue (key, (cost, vertex)) rest found
        match isGoal: goal vertex with
          | True =>
            let (state, trailsGood, queueBound) := invariant
            let (queuedReach, _, bestOpen) := state
            let member := Set.containsMin queue (key, (cost, vertex)) least
            let (sameKey, _) := queuedReach key cost vertex member
            let (Witness known (Both got le)) := queueBound key cost vertex member
            let atCost: known = cost := match bestOpen vertex known got with
              | Inl queued =>
                let below :=
                  Graph.minLeast queue key (cost, vertex) least (known + heuristic vertex) (known, vertex) queued
                Nat.leAntisym known cost le arithmetic
              | Inr (Both notGoal _) => Void.impossible (Bool.falseNotTrue (Eq.trans notGoal.flipped isGoal))
            let gotCost: costs.get best vertex = Some cost := rewrite <- atCost then got
            let (Witness trail (Both trailGot good)) := trailsGood vertex cost gotCost
            let hereIs: InfiniteGraph.aStarTrail trails vertex = trail := rewrite trailGot
            let (inSources, walked, walkCost) := good
            path total returned =>
              let same := InfiniteGraph.Search.foundInjective returned
              let pathIs: path = [trail.fst, ..trail.snd.reverse.map Pair.fst] :=
                Eq.trans (Eq.cong Pair.fst same).flipped (rewrite hereIs)
              let totalIs: total = cost := (Eq.cong Pair.snd same).flipped
              (
                trail.fst,
                trail.snd.reverse,
                vertex,
                inSources,
                walked,
                isGoal,
                Eq.trans walkCost totalIs.flipped,
                pathIs
              )
          | False =>
            match current: costs.get best vertex == Some cost with
              | False =>
                InfiniteGraph.aStarPathFromSound graph costs sources heuristic goal expansions rest best trails
                    rest.popMin byComputing
                    (rewrite restIs then
                      InfiniteGraph.aStarPathSkipKeeps graph costs sources heuristic goal queue best trails key cost
                          vertex
                          (DecEq.soundFalse _ _ current)
                          invariant)
                    [decreasing := Nat.LexLess.Second byComputing
                      (Set.sizePopMin queue (key, (cost, vertex)) rest found)]
              | True =>
                match expansions with
                  | Zero => path total none => (InfiniteGraph.Search.gaveUpNotFound (path, total) none).impossible
                  | Succ fewer =>
                    let here := InfiniteGraph.aStarTrail trails vertex
                    let relaxed :=
                      InfiniteGraph.aStarPathRelax costs heuristic cost
                        (onto weight => (here.fst, [(onto, weight), ..here.snd]))
                        (graph.edges vertex)
                        rest
                        best
                        trails
                    InfiniteGraph.aStarPathFromSound graph costs sources heuristic goal fewer relaxed.fst
                        relaxed.snd.fst relaxed.snd.snd relaxed.fst.popMin byComputing
                        (rewrite restIs then
                          InfiniteGraph.aStarPathExpandKeeps graph costs sources heuristic goal queue best trails key
                              cost vertex least current.read isGoal invariant)

--| The state A* with paths starts from: the sources relaxed into an empty
--| queue and table, each with the trail of no steps.
theorem InfiniteGraph.aStarPathStartState ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool):
    InfiniteGraph.AStarPathState graph costs sources heuristic goal
      (InfiniteGraph.aStarPathRelax costs heuristic 0
        (source _ => (source, []))
        (sources.map (source => (source, 0)))
        Set.empty
        costs.empty
        Map.empty).fst
      (InfiniteGraph.aStarPathRelax costs heuristic 0
        (source _ => (source, []))
        (sources.map (source => (source, 0)))
        Set.empty
        costs.empty
        Map.empty).snd.fst
      (InfiniteGraph.aStarPathRelax costs heuristic 0
        (source _ => (source, []))
        (sources.map (source => (source, 0)))
        Set.empty
        costs.empty
        Map.empty).snd.snd :=
  let starts := sources.map (source => (source, 0))
  let trailOf: v → Nat → (v, List (v, Nat)) := source _ => (source, [])
  let same := InfiniteGraph.aStarPathRelaxAgrees costs heuristic 0 trailOf starts Set.empty costs.empty Map.empty
  let sameQueue := Eq.cong Pair.fst same
  let sameBest := Eq.cong Pair.snd same
  (
    rewrite sameQueue, sameBest then
      InfiniteGraph.aStarStartState graph costs sources heuristic goal (vertex cost => Unit) (source member => Trivial),
    InfiniteGraph.aStarPathRelaxTrails graph costs sources heuristic 0 trailOf starts Set.empty costs.empty Map.empty
      (start weight member =>
        let (Witness source (Both inSources made)) :=
          List.memMapElim (source => (source, 0)) (start, weight) sources member
        let sameVertex: source = start := Eq.cong Pair.fst made
        let zero: 0 = weight := Eq.cong Pair.snd made
        (rewrite <- sameVertex then inSources, byComputing, rewrite <- zero))
      (vertex found got => (Option.noneNotSome found (Eq.trans (costs.getEmpty vertex).flipped got)).impossible),
    (key cost vertex there =>
      rewrite sameQueue at there then
        rewrite sameBest then
          match InfiniteGraph.aStarRelaxAdded costs heuristic 0 starts Set.empty costs.empty key cost vertex there with
            | Inl none => cases
            | Inr (Witness weight (Both member (Both sameCost sameKey))) =>
              rewrite sameCost then
                InfiniteGraph.aStarRelaxCovers costs heuristic 0 starts Set.empty costs.empty vertex weight member)
  )

--| A* with paths over any cost table returns what `AStarPathResult` says.
theorem InfiniteGraph.aStarPathWithSound ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat):
    InfiniteGraph.AStarPathResult graph sources goal (graph.aStarPathWith costs sources heuristic goal expansions) :=
  let start :=
    InfiniteGraph.aStarPathRelax costs heuristic 0
      (source _ => (source, []))
      (sources.map (source => (source, 0)))
      Set.empty
      costs.empty
      Map.empty
  InfiniteGraph.aStarPathFromSound graph costs sources heuristic goal expansions start.fst start.snd.fst start.snd.snd
      start.fst.popMin byComputing
      (InfiniteGraph.aStarPathStartState graph costs sources heuristic goal)

--| A* with paths takes the search's steps over any cost table: the same
--| answer, with the path dropped.
theorem InfiniteGraph.aStarPathWithAgrees ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (costs: Graph.Costs v t)
    (sources: List v) (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat):
    (graph.aStarPathWith costs sources heuristic goal expansions).map Pair.snd
      = graph.aStarWith costs sources heuristic goal expansions :=
  let starts := sources.map (source => (source, 0))
  let trailOf: v → Nat → (v, List (v, Nat)) := source _ => (source, [])
  let start := InfiniteGraph.aStarPathRelax costs heuristic 0 trailOf starts Set.empty costs.empty Map.empty
  let same := InfiniteGraph.aStarPathRelaxAgrees costs heuristic 0 trailOf starts Set.empty costs.empty Map.empty
  let result :=
    InfiniteGraph.aStarPathFromAgrees graph costs heuristic goal expansions start.fst start.snd.fst start.snd.snd
        start.fst.popMin byComputing
  rewrite <- Eq.cong Pair.fst same, <- Eq.cong Pair.snd same then result

--| A path `InfiniteGraph.aStarPath` returns is a walk: its steps lead from
--| one of the `sources` to a goal, they cost the returned cost, and the
--| path is the source then the vertices the steps reach. It is true of any
--| heuristic, as [`InfiniteGraph.aStarSound`] is.
theorem InfiniteGraph.aStarPathSound ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (expansions cost: Nat) (path: List v)
    (returned: graph.aStarPath sources heuristic goal expansions = Found (path, cost)):
    ∃ (source: v) (steps: List (v, Nat)) (finish: v) => (source ∈ sources)
      ∧ (graph.Walk source steps finish)
      ∧ (goal finish)
      ∧ (Graph.cost steps = cost)
      ∧ (path = [source, ..steps.map Pair.fst]) :=
  InfiniteGraph.aStarPathWithSound graph Graph.mapCosts sources heuristic goal expansions path cost returned

--| `InfiniteGraph.aStarPath` agrees with [`InfiniteGraph.aStar`]: dropping
--| the path from its answer gives `aStar`'s. So it finds, finds nothing, or
--| gives up exactly when `aStar` does, with the same cost, and each theorem
--| about `aStar`'s answer holds for it
--| ([`InfiniteGraph.aStarPathShortest`], [`InfiniteGraph.aStarUnreachable`]).
theorem InfiniteGraph.aStarPathAgrees ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (expansions: Nat):
    (graph.aStarPath sources heuristic goal expansions).map Pair.snd = graph.aStar sources heuristic goal expansions :=
  InfiniteGraph.aStarPathWithAgrees graph Graph.mapCosts sources heuristic goal expansions

--| With a consistent heuristic, the cost `InfiniteGraph.aStarPath` returns is
--| the least cost of a walk from one of the `sources` to a goal.
theorem InfiniteGraph.aStarPathShortest ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v)
    (heuristic: v → Nat) (goal: v → Bool) (expansions cost: Nat)
    (path: List v) (consistent: graph.Consistent heuristic goal)
    (returned: graph.aStarPath sources heuristic goal expansions = Found (path, cost)):
    graph.LeastCost sources goal cost :=
  InfiniteGraph.aStarShortest graph sources heuristic goal expansions cost consistent
    (Eq.trans
      (Eq.cong (.map Pair.snd) returned).flipped
      (InfiniteGraph.aStarPathAgrees graph sources heuristic goal expansions)).flipped

test "InfiniteGraph.aStarPath returns the path and cost aStar finds" :=
  -- The grid of the `aStar` test: 6 by 4, a wall down column 2 with a gap at row 3.
  let grid := InfiniteGraph.fromNeighbours ((x, y) =>
    [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)].filter ((nextX, nextY) =>
      (nextX != x || nextY != y) && nextX < 6 && nextY < 4 && (nextX != 2 || nextY == 3)))
  let distance := (a b: Nat) => if a < b then b - a else a - b
  let target := (5, 0)
  let manhattan := (x, y) => distance x target.fst + distance y target.snd
  let steps := (path: List (Nat, Nat)) => path.zip (path.drop 1)
  match grid.aStarPathTo [(0, 0)] (heuristic := manhattan) target (expansions := 100) with
    | Found (path, cost) =>
      cost == 11
        ∧ path.length == 12
        ∧ path.head == Some (0, 0)
        ∧ path.last == Some target
        -- Each step moves to a neighbour, and the walk passes the wall's gap.
        ∧ (steps path).all ((from, onto) => distance from.fst onto.fst + distance from.snd onto.snd == 1)
        ∧ path.contains (2, 3)
    | _ => False

test "InfiniteGraph.aStarPath agrees with aStar on every outcome" :=
  let grid := InfiniteGraph.fromNeighbours ((x, y) =>
    [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)].filter ((nextX, nextY) =>
      (nextX != x || nextY != y) && nextX < 6 && nextY < 4 && (nextX != 2 || nextY == 3)))
  let cost := (search: InfiniteGraph.Search (List (Nat, Nat), Nat)) => search.map Pair.snd
  cost (grid.aStarPathTo [(0, 0)] (heuristic := _ => 0) (5, 0) (expansions := 100))
    == grid.aStarTo [(0, 0)] (heuristic := _ => 0) (5, 0) (expansions := 100)
    ∧ cost (grid.aStarPathTo [(0, 0)] (heuristic := _ => 0) (5, 0) (expansions := 19)) == GaveUp
    ∧ cost (grid.aStarPathTo [(0, 0)] (heuristic := _ => 0) (7, 7) (expansions := 1000)) == Unreachable
    ∧ grid.aStarPathTo [(0, 0)] (heuristic := _ => 0) (0, 0) (expansions := 0) == Found ([(0, 0)], 0)

test "InfiniteGraph.aStarPath follows the edges' costs and picks the nearest source" :=
  let graph := InfiniteGraph.fromEdges (n =>
    if n == 0 then [(1, 5), (2, 1)]
    else if n == 2 then [(1, 1)]
    else [])
  graph.aStarPathTo [0] (heuristic := _ => 0) 1 (expansions := 10) == Found ([0, 2, 1], 2)
    ∧ graph.aStarPathTo [0, 2] (heuristic := _ => 0) 1 (expansions := 10) == Found ([2, 1], 1)
    ∧ graph.aStarPath [0] (heuristic := _ => 0) (goal := n => n == 2) (expansions := 10) == Found ([0, 2], 1)
    ∧ graph.aStarPathTo [0] (heuristic := _ => 0) 3 (expansions := 10) == Unreachable
