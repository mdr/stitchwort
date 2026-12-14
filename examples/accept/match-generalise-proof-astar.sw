-- A `match` on an A* search in a goal that passes it to `toOption` with a
-- proof that it doesn't give up, written in place (`aStarOfBound …`): the
-- proof is taken out as a variable of type `s ≠ GaveUp`, so the `match`
-- needs no lemma restated over a proof parameter
-- (docs/proposals/match-generalise-proofs.md).
import Std (InfiniteGraph, Option, Nat)
import Std.InfiniteGraph.Search (Found)

theorem boundedFound ∀ [auto ord: Ord v] (graph: InfiniteGraph v) (sources: List v) (heuristic: v → Nat)
    (goal: v → Bool) (vertices: Nat) (consistent: graph.Consistent heuristic goal)
    (bounded: graph.Bounded sources vertices) (value: Nat)
    (found: graph.aStar sources heuristic goal vertices = Found value):
    (graph.aStar sources heuristic goal vertices).toOption
      (InfiniteGraph.aStarOfBound graph sources heuristic goal vertices vertices consistent bounded
        (Nat.leRefl vertices))
      = Some value :=
  match graph.aStar sources heuristic goal vertices with
    | Found cost => rewrite InfiniteGraph.Search.foundInjective found
