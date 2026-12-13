--| The walks of a grid's graph (`stepGraph`, GridGraph.sw) are the paths of
--| `isPath` through the positions that can be stepped onto, and a walk costs the
--| sum of what stepping onto each of its positions costs. With std's
--| `Graph.distancesShortest` or `Graph.breadthFirstShortest`, that makes
--| what the searches find the cheapest paths.

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bool, DecEq, Eq, Exists, Graph, List, Nat, Option)

--| Whether a position can be stepped onto...
def canStepOnto (stepCost: Position → Option Nat) (position: Position): Bool := (stepCost position).isSome

--| ...and what stepping onto it costs (0 where it can't be).
def stepCostOf (stepCost: Position → Option Nat) (position: Position): Nat := (stepCost position).getOrElse 0

--| A step of the graph goes to an adjacent position that can be stepped onto,
--| costing what stepping onto it costs...
theorem stepEdgeElim ∀ (stepCost: Position → Option Nat) (from next: Position) (weight: Nat)
    (edge: (next, weight) ∈ stepEdges stepCost from):
    adjacent from next = True ∧ stepCost next = Some weight :=
  Exists.elim
    (List.anyMember _ from.neighbours
      (List.memFilterMapElim
        (other => stepCost other |> .map (cost => (other, cost)))
        (next, weight)
        from.neighbours
        edge))
    (other both =>
      let (Both isNeighbour made) := both
      match found: stepCost other with
        | Some cost =>
          let same: (other, cost) = (next, weight) := Option.someInjective made
          rewrite <- Eq.cong Pair.fst same, <- Eq.cong Pair.snd same then
            Both (neighbourAdjacent from other isNeighbour) found)

--| ...and each such step is one of the graph's.
theorem stepEdgeIntro ∀ (stepCost: Position → Option Nat) (from next: Position) (cost: Nat)
    (near: adjacent from next = True)
    (found: stepCost next = Some cost):
    (next, cost) ∈ stepEdges stepCost from :=
  List.memFilterMapIntro
    (other => stepCost other |> .map (cost => (other, cost)))
    next
    (next, cost)
    from.neighbours
    (adjacentNeighbour from next near)
    (rewrite found)

--| A walk is a path through the positions it steps onto, and costs what
--| stepping onto them costs...
theorem walkPath ∀ (stepCost: Position → Option Nat) (vertices: List Position)
    (complete: ∀ (position: Position) (cost: Nat) => stepCost position = Some cost → position ∈ vertices)
    (start: Position) (path: List (Position, Nat))
    (finish: Position) (walked: (stepGraph stepCost vertices complete).Walk start path finish):
    isPath (canStepOnto stepCost) start (path.map Pair.fst) finish = True
      ∧ Graph.cost path = (path.map Pair.fst).sumBy (stepCostOf stepCost) :=
  match path, walked with
    | [], walked => Both (rewrite walked then DecEq.refl finish) byComputing
    | [(next, weight), ..rest], (Both edge later) =>
      let (Both near found) := stepEdgeElim stepCost start next weight edge
      let (Both restPath restCost) := walkPath stepCost vertices complete next rest finish later
      let steppable: stepCostOf stepCost next = weight := rewrite found
      Both
        (Both near (Both (rewrite found) restPath))
        (arithmetic [Graph.costCons next weight rest, List.sumByCons (rest.map Pair.fst) next (stepCostOf stepCost)])

--| ...and a path is a walk, each step costing what stepping onto its position
--| costs...
theorem pathWalk ∀ (stepCost: Position → Option Nat) (vertices: List Position)
    (complete: ∀ (position: Position) (cost: Nat) => stepCost position = Some cost → position ∈ vertices)
    (start: Position) (steps: List Position) (finish: Position)
    (path: isPath (canStepOnto stepCost) start steps finish = True):
    (stepGraph stepCost vertices complete).Walk start (steps.map (next => (next, stepCostOf stepCost next))) finish :=
  match steps with
    | [] => path.read
    | [next, ..rest] =>
      let near := path.left
      let rest2 := path.right
      match found: stepCost next with
        | Some cost =>
          Both
            (stepEdgeIntro stepCost start next cost near found)
            (pathWalk stepCost vertices complete next rest finish rest2)

--| ...costing the sum of what stepping onto its positions costs.
theorem pathWalkCost ∀ (stepCost: Position → Option Nat) (steps: List Position):
    Graph.cost (steps.map (next => (next, stepCostOf stepCost next))) = steps.sumBy (stepCostOf stepCost) :=
  match steps with
    | [] => byComputing
    | [next, ..rest] =>
      arithmetic [
        Graph.costCons next (stepCostOf stepCost next) (rest.map (next => (next, stepCostOf stepCost next))),
        pathWalkCost stepCost rest,
        List.sumByCons rest next (stepCostOf stepCost)
      ]

--| Where stepping onto any position costs 1, a path through the positions that
--| can be stepped onto costs its number of steps (for `Graph.breadthFirst`).
theorem unitPathCost ∀ (stepCost: Position → Option Nat)
    (unit: ∀ (position: Position) (cost: Nat) => stepCost position = Some cost → cost = 1)
    (from: Position) (steps: List Position) (to: Position)
    (path: isPath (canStepOnto stepCost) from steps to = True):
    steps.sumBy (stepCostOf stepCost) = steps.length :=
  match steps with
    | [] => byComputing
    | [next, ..rest] =>
      let one := unitStepCost stepCost unit next path.right.left
      let restCost := unitPathCost stepCost unit next rest to path.right.right
      arithmetic [List.sumByCons rest next (stepCostOf stepCost)]

--| Stepping onto a position that can be stepped onto costs 1, there.
theorem unitStepCost ∀ (stepCost: Position → Option Nat)
    (unit: ∀ (position: Position) (cost: Nat) => stepCost position = Some cost → cost = 1) (position: Position)
    (steppable: canStepOnto stepCost position = True):
    stepCostOf stepCost position = 1 :=
  match found: stepCost position with | Some cost => unit position cost found

-- Paths

--| A path through positions allowed by one test is a path by any test that
--| allows them too.
theorem isPathWeaken ∀ (f g: Position → Bool)
    (weaker: ∀ (position: Position) => f position = True → g position = True)
    (from: Position) (steps: List Position) (to: Position)
    (path: isPath f from steps to = True):
    isPath g from steps to = True :=
  match steps with
    | [] => path
    | [next, ..rest] =>
      Both path.left (Both (weaker next path.right.left) (isPathWeaken f g weaker next rest to path.right.right))

--| A path through positions allowed by one test is a path by another that
--| agrees with it.
theorem isPathCong ∀ (f g: Position → Bool)
    (same: ∀ (position: Position) => f position = g position)
    (from: Position) (steps: List Position) (to: Position):
    isPath f from steps to = isPath g from steps to :=
  match steps with
    | [] => byComputing
    | [next, ..rest] => rewrite same next, isPathCong f g same next rest to

--| A path, then another from where it ends.
theorem isPathAppend ∀ (allowed: Position → Bool) (more: List Position) (to from: Position)
    (steps: List Position) (middle: Position)
    (path: isPath allowed from steps middle = True)
    (after: isPath allowed middle more to = True):
    isPath allowed from (steps ++ more) to = True :=
  match steps with
    | [] => rewrite path.read then after
    | [next, ..rest] =>
      Both path.left (Both path.right.left (isPathAppend allowed more to next rest middle path.right.right after))

--| A path from an allowed position ends at one.
theorem isPathEnd ∀ (allowed: Position → Bool) (from: Position) (steps: List Position) (to: Position)
    (start: allowed from = True)
    (path: isPath allowed from steps to = True):
    allowed to = True :=
  match steps with
    | [] => rewrite <- path.read then start
    | [next, ..rest] => isPathEnd allowed next rest to path.right.left path.right.right

--| `count` steps right along row `row`, from column `column`...
def rightSteps (row column: Nat): Nat → List Position
  | Zero => []
  | Succ count => [{ row, column = column + 1 }, ..rightSteps row (column + 1) count]

--| ...and `count` steps down column `column`, from row `row`.
def downSteps (row column: Nat): Nat → List Position
  | Zero => []
  | Succ count => [{ row = row + 1, column }, ..downSteps (row + 1) column count]

--| Steps right through allowed positions are a path...
theorem rightPath ∀ (allowed: Position → Bool) (row column count: Nat)
    (open: ∀ (k: Nat) => column < k → k ≤ column + count → allowed { row, column = k } = True):
    isPath allowed { row, column } (rightSteps row column count) { row, column = column + count } = True :=
  match count with
    | Zero => rewrite Nat.addZero column then DecEq.refl ({ row, column }: Position)
    | Succ count =>
      let later := rightPath allowed row (column + 1) count (k above below => open k (arithmetic) (arithmetic))
      let same: column + 1 + count = column + Succ count := arithmetic
      Both (rightAdjacent row column) (Both (open (column + 1) (arithmetic) (arithmetic)) (rewrite <- same then later))

--| ...and so are steps down.
theorem downPath ∀ (allowed: Position → Bool) (column row count: Nat)
    (open: ∀ (k: Nat) => row < k → k ≤ row + count → allowed { row = k, column } = True):
    isPath allowed { row, column } (downSteps row column count) { row = row + count, column } = True :=
  match count with
    | Zero => rewrite Nat.addZero row then DecEq.refl ({ row, column }: Position)
    | Succ count =>
      let later := downPath allowed column (row + 1) count (k above below => open k (arithmetic) (arithmetic))
      let same: row + 1 + count = row + Succ count := arithmetic
      Both (downAdjacent row column) (Both (open (row + 1) (arithmetic) (arithmetic)) (rewrite <- same then later))

--| Along the top row, then down the last column, of `height` rows and
--| `width` columns.
def route (height width: Nat): List Position :=
  rightSteps (row := 0) (column := 0) (width - 1) ++ downSteps (row := 0) (column := width - 1) (height - 1)

--| If every position within `height` rows and `width` columns is allowed,
--| the route is a path from the top left to the bottom right.
theorem routePath ∀ (allowed: Position → Bool) (height width: Nat)
    (tall: 0 < height)
    (wide: 0 < width)
    (open: ∀ (position: Position) => position.within height width = True → allowed position = True):
    isPath allowed { row = 0, column = 0 } (route height width) { row = height - 1, column = width - 1 } = True :=
  isPathAppend allowed
    (downSteps 0 (width - 1) (height - 1))
    { row = height - 1, column = width - 1 }
    { row = 0, column = 0 }
    (rightSteps 0 0 (width - 1))
    { row = 0, column = width - 1 }
    (rightPath allowed 0 0 (width - 1) (k above below => open { row = 0, column = k } (Both (arithmetic) (arithmetic))))
    (downPath allowed (width - 1) 0 (height - 1) (k above below =>
      open { row = k, column = width - 1 } (Both (arithmetic) (arithmetic))))

-- A grid's graph of single steps

--| Whether a position of the grid is open: its cell passes `isOpen`. Off the
--| grid, nothing is.
def gridOpen (grid: Grid a) (isOpen: a → Bool) (position: Position): Bool := grid.at position |> .any isOpen

--| What stepping onto a position of `grid.graph isOpen` costs.
def gridStepCost (grid: Grid a) (isOpen: a → Bool): Position → Option Nat :=
  cellsStepCost grid.rows (_ cell => if isOpen cell then Some 1 else None)

--| `grid.graph isOpen` can step onto the open positions...
theorem gridCanStepOnto ∀ (grid: Grid a) (isOpen: a → Bool) (position: Position):
    canStepOnto (gridStepCost grid isOpen) position = gridOpen grid isOpen position :=
  match found: cellAt grid.rows position with
    | None => byComputing
    | Some cell =>
      match open: isOpen cell with
        | True | False => byComputing

--| ...each step costing 1.
theorem gridStepCostUnit ∀ (grid: Grid a) (isOpen: a → Bool) (position: Position) (cost: Nat)
    (found: gridStepCost grid isOpen position = Some cost):
    cost = 1 :=
  match at: cellAt grid.rows position with
    | Some cell =>
      match open: isOpen cell with
        | True => (Option.someInjective found).flipped

--| A walk of `grid.graph isOpen` is a path through open positions, costing
--| its number of steps...
theorem gridWalkPath ∀ (grid: Grid a) (isOpen: a → Bool) (start: Position) (path: List (Position, Nat))
    (finish: Position) (walked: (grid.graph isOpen).Walk start path finish):
    isPath (gridOpen grid isOpen) start (path.map Pair.fst) finish = True ∧ Graph.cost path = path.length :=
  let stepCost := gridStepCost grid isOpen
  let (Both stepPath cost) :=
    walkPath stepCost
      ((cells grid.rows).map Pair.fst)
      (position c found =>
        cellsStepCostListed grid.rows (_ cell => if isOpen cell then Some 1 else None) position c found)
      start
      path
      finish
      walked
  let opened :=
    rewrite isPathCong
          (canStepOnto stepCost)
          (gridOpen grid isOpen)
          (gridCanStepOnto grid isOpen)
          start
          (path.map Pair.fst)
          finish at stepPath then
      stepPath
  let unit := unitPathCost stepCost (gridStepCostUnit grid isOpen) start (path.map Pair.fst) finish stepPath
  Both opened (rewrite cost, unit then List.lengthMap path Pair.fst)

--| ...and a path through open positions is a walk costing its number of
--| steps.
theorem gridPathWalk ∀ (grid: Grid a) (isOpen: a → Bool) (start: Position) (steps: List Position) (finish: Position)
    (path: isPath (gridOpen grid isOpen) start steps finish = True):
    ∃ (walk: List (Position, Nat)) => (grid.graph isOpen).Walk start walk finish ∧ Graph.cost walk = steps.length :=
  let stepCost := gridStepCost grid isOpen
  let stepPath: isPath (canStepOnto stepCost) start steps finish = True :=
    rewrite isPathCong
          (canStepOnto stepCost)
          (gridOpen grid isOpen)
          (gridCanStepOnto grid isOpen)
          start
          steps
          finish then
      path
  Witness
    (steps.map (next => (next, stepCostOf stepCost next)))
    (Both
      (pathWalk stepCost
        ((cells grid.rows).map Pair.fst)
        (position c found =>
          cellsStepCostListed grid.rows (_ cell => if isOpen cell then Some 1 else None) position c found)
        start
        steps
        finish
        stepPath)
      (rewrite pathWalkCost stepCost steps then
        unitPathCost stepCost (gridStepCostUnit grid isOpen) start steps finish stepPath))

--| Adjacency goes both ways.
theorem adjacentSymmetric ∀ (from to: Position): adjacent from to = adjacent to from := match from, to with
  | { row = a, column = b }, { row = c, column = d } =>
    rewrite DecEq.eqComm a c,
        DecEq.eqComm b d,
        Bool.orComm (b + 1 == d) (d + 1 == b),
        Bool.orComm (a + 1 == c) (c + 1 == a)

--| A path from an allowed position can be walked back, in as many steps.
--| Proof idea: walk the rest back to the first step's position, then step
--| back to the start, which is allowed and adjacent (`adjacentSymmetric`).
theorem isPathReverse ∀ (allowed: Position → Bool) (from: Position) (steps: List Position) (to: Position)
    (start: allowed from = True)
    (path: isPath allowed from steps to = True):
    ∃ (back: List Position) => isPath allowed to back from = True ∧ back.length = steps.length :=
  match steps with
    | [] => Witness [] (Both (rewrite <- path.read then DecEq.refl from) byComputing)
    | [next, ..rest] =>
      let (Witness back (Both backPath backLength)) :=
        isPathReverse allowed next rest to path.right.left path.right.right
      let last: isPath allowed next [from] from = True :=
        Both (rewrite adjacentSymmetric next from then path.left) (Both start (DecEq.refl from))
      Witness
        (back ++ [from])
        (Both
          (isPathAppend allowed [from] from to back next backPath last)
          (rewrite List.lengthAppend back [from] then arithmetic))

--| In a grid's graph, what an open position reaches reaches it back.
theorem gridReachableBack ∀ (grid: Grid a) (isOpen: a → Bool) (from to: Position)
    (open: gridOpen grid isOpen from = True) (reached: (grid.graph isOpen).Reachable [from] to):
    (grid.graph isOpen).Reachable [to] from :=
  let (Witness source (Witness walk (Both member walked))) := reached
  let same: source = from := match member with
    | Inl here => here.flipped
    | Inr none => none.impossible
  let (Both path cost) := gridWalkPath grid isOpen source walk to walked
  let (Witness back (Both backPath backLength)) :=
    isPathReverse (gridOpen grid isOpen) from (walk.map Pair.fst) to open (rewrite <- same then path)
  let (Witness backWalk (Both backWalked backCost)) := gridPathWalk grid isOpen to back from backPath
  Witness to (Witness backWalk (Both (Inl byComputing) backWalked))

--| Every edge of `grid.graph isOpen` costs 1 (for `Graph.breadthFirstShortest`).
theorem gridGraphUnit ∀ (grid: Grid a) (isOpen: a → Bool) (vertex next: Position) (weight: Nat)
    (edge: (next, weight) ∈ (grid.graph isOpen).edges vertex):
    weight = 1 :=
  gridStepCostUnit grid isOpen next weight (stepEdgeElim (gridStepCost grid isOpen) vertex next weight edge).right

--| Each position a path steps onto is reached by a path from its start.
theorem isPathPrefix ∀ (allowed: Position → Bool) (from: Position) (steps: List Position) (to: Position)
    (path: isPath allowed from steps to = True) (tile: Position)
    (member: tile ∈ steps):
    ∃ (before: List Position) => isPath allowed from before tile = True :=
  match steps, member with
    | [next, ..rest], Inl same =>
      Witness [next] (Both path.left (Both path.right.left (rewrite same then DecEq.refl tile)))
    | [next, ..rest], Inr later =>
      let (Witness before reached) := isPathPrefix allowed next rest to path.right.right tile later
      Witness [next, ..before] (Both path.left (Both path.right.left reached))
