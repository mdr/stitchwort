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
