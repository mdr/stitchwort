--| The program's graph is the puzzle's steps: its safe positions are the
--| spec's (`safeAgrees`), a walk in it is a path of the spec's taking as many
--| steps as it costs (`walkSteps`), and back (`pathSteps`), by the shared
--| grid code's `walkPath` and `pathWalk`. A path with more bytes fallen is
--| one with fewer (`safeFewer`, and `isPathWeaken`).

namespace Aoc.Year2024.Day18.Proofs
import Aoc.Year2024.Day18 (..)
import Aoc.Year2024.Day18.Spec (..)
import Aoc.Common (Position, isPath, positions)
import Aoc.Common.Proofs (
  canStepOnto,
  stepCostOf,
  isPathCong,
  pathWalk,
  pathWalkCost,
  stepEdgeElim,
  unitPathCost,
  walkPath
)
import Std (And, Bool, Eq, Graph, List, Map, Nat, Option, Set)

--| The program's corrupted set holds the bytes fallen.
theorem safeAgrees ∀ (size: Nat) (bytes: List Position) (fallen: Nat) (position: Position):
    (MemorySpace.after size bytes fallen).isSafe position = isSafe size (bytes.take fallen) position :=
  rewrite Set.containsFromList position (bytes.take fallen),
      List.anyCong (bytes.take fallen) (other => Map.Spec.sameKey position other) (other => other == position) (other =>
        Map.Spec.sameKeyDecide position other)

--| A position can be stepped onto exactly when the spec says it is safe.
theorem canStepOntoSafe ∀ (size: Nat) (bytes: List Position) (fallen: Nat) (position: Position):
    canStepOnto (MemorySpace.after size bytes fallen).stepCost position = isSafe size (bytes.take fallen) position :=
  rewrite <- safeAgrees size bytes fallen position then
    match safe: (MemorySpace.after size bytes fallen).isSafe position with | True | False => byComputing

--| Stepping onto a position costs one step...
theorem stepCostUnit ∀ (memory: MemorySpace) (position: Position) (cost: Nat)
    (found: memory.stepCost position = Some cost):
    cost = 1 :=
  match safe: memory.isSafe position with | True => (Option.someInjective found).flipped

--| ...so each edge of the graph costs one.
theorem unitSteps ∀ (memory: MemorySpace) (state next: Position) (weight: Nat)
    (edge: (next, weight) ∈ memory.graph.edges state):
    weight = 1 :=
  stepCostUnit memory next weight (And.right (stepEdgeElim memory.stepCost state next weight edge))

--| A walk in the graph is a path of the spec's, its cost its number of
--| steps...
theorem walkSteps ∀ (size: Nat) (bytes: List Position) (fallen: Nat) (from: Position) (path: List (Position, Nat))
    (to: Position) (walked: (MemorySpace.after size bytes fallen).graph.Walk from path to):
    isPath (isSafe size (bytes.take fallen)) from (path.map Pair.fst) to = True
      ∧ Graph.cost path = (path.map Pair.fst).length :=
  let memory := MemorySpace.after size bytes fallen
  let (Both stepping costs) :=
    walkPath memory.stepCost
      (positions size size)
      (position cost found => memory.stepCostListed position cost found)
      from
      path
      to
      walked
  Both
    (rewrite <- isPathCong
          (canStepOnto memory.stepCost)
          (isSafe size (bytes.take fallen))
          (canStepOntoSafe size bytes fallen)
          from
          (path.map Pair.fst)
          to then
      stepping)
    (Eq.trans costs (unitPathCost memory.stepCost (stepCostUnit memory) from (path.map Pair.fst) to stepping))

--| ...and a path of the spec's is a walk, costing its number of steps.
theorem pathSteps ∀ (size: Nat) (bytes: List Position) (fallen: Nat) (from: Position)
    (steps: List Position) (to: Position)
    (path: isPath (isSafe size (bytes.take fallen)) from steps to = True):
    (MemorySpace.after size bytes fallen).graph.Walk from
      (steps.map (next => (next, stepCostOf (MemorySpace.after size bytes fallen).stepCost next)))
      to
      ∧ Graph.cost (steps.map (next => (next, stepCostOf (MemorySpace.after size bytes fallen).stepCost next)))
        = steps.length :=
  let memory := MemorySpace.after size bytes fallen
  let stepping: isPath (canStepOnto memory.stepCost) from steps to = True :=
    rewrite isPathCong
          (canStepOnto memory.stepCost)
          (isSafe size (bytes.take fallen))
          (canStepOntoSafe size bytes fallen)
          from
          steps
          to then
      path
  Both
    (pathWalk memory.stepCost
      (positions size size)
      (position cost found => memory.stepCostListed position cost found)
      from
      steps
      to
      stepping)
    (Eq.trans
      (pathWalkCost memory.stepCost steps)
      (unitPathCost memory.stepCost (stepCostUnit memory) from steps to stepping))

--| A position safe with more bytes fallen is safe with fewer.
theorem safeFewer ∀ (size: Nat) (bytes: List Position) (fewer more: Nat)
    (le: fewer ≤ more) (position: Position)
    (safe: isSafe size (bytes.take more) position = True):
    isSafe size (bytes.take fewer) position = True :=
  let inside := safe.left
  let clear := safe.right
  match there: (bytes.take fewer).contains position with
    | True =>
      let worse := containsTakeMono position bytes fewer more le there
      rewrite worse at clear then cases
    | False => Both inside byComputing
