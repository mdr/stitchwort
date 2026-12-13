--| The graph of plots finds the region: in `plotGraph`, an edge is a touching
--| plot growing the same plant (`plotGraphEdge`), so the plots reachable from
--| `plot` are those joined to it (`plotGraphReachable`), and from a plot
--| growing a plant `regionOf` lists exactly them (`regionOfIsRegion`), each
--| once (`regionOfDistinct`).

namespace Aoc.Year2024.Day12.Proofs
import Aoc.Year2024.Day12 (..)
import Aoc.Common (Position)
import Aoc.Year2024.Day12.Spec (..)
import Std (And, Bool, Eq, Exists, Graph, Iff, List, Nat, Option, Set)

--| A neighbour growing the same plant is a touching plot, and the other way
--| round.
theorem memSameNeighbours ∀ (garden: Garden) (plot other: Position):
    (other ∈ garden.sameNeighbours plot) ↔ (touches garden plot other = True) :=
  match grows: garden.plantAt plot with
    | None => {
      forward = .impossible,
      backward = touching =>
        let Both _ same := touching
        let (plant, here, _) := growSameElim garden plot other same
        (Option.noneNotSome plant (Eq.trans grows.flipped here)).impossible
    }
    | Some plant => {
      forward = member => growingTouches garden plant plot other grows member,
      backward = touching => touchingGrowing garden plant plot other grows touching
    }

--| The edges of the graph of plots lead to the touching plots, at a cost of 1.
theorem plotGraphEdge ∀ (garden: Garden) (plot other: Position) (weight: Nat):
    ((other, weight) ∈ garden.plotGraph.edges plot) ↔ ((touches garden plot other = True) ∧ (weight = 1)) :=
  let edges := Graph.fromNeighboursEdge garden.sameNeighbours garden.positions plot other weight
  {
    forward = edge =>
      let (neighbour, unit, _) := edges.forward edge
      ((memSameNeighbours garden plot other).forward neighbour, unit),
    backward = (touching, unit) =>
      let Both _ same := touching
      let (plant, _, there) := growSameElim garden plot other same
      edges.backward (
        (memSameNeighbours garden plot other).backward touching,
        unit,
        garden.positionsComplete other plant there
      )
  }

--| Touching goes both ways, so the graph of plots is symmetric.
theorem plotGraphSymmetric ∀ (garden: Garden): garden.plotGraph.Symmetric := plot other weight edge =>
  let (touching, _) := (plotGraphEdge garden plot other weight).forward edge
  (1, (plotGraphEdge garden other plot 1).backward (touchesSymmetric garden plot other touching, byComputing))

--| A walk in the graph of plots is a chain of touching plots.
theorem walkJoined ∀ (garden: Garden) (start: Position) (path: List (Position, Nat))
    (finish: Position) (walked: garden.plotGraph.Walk start path finish):
    Joined garden start finish :=
  match path, walked with
    | [], walked => rewrite walked then joinedRefl garden finish
    | [(next, weight), ..rest], (edge, onward) =>
      let (touching, _) := (plotGraphEdge garden start next weight).forward edge
      joinedTrans garden start next finish
        (joinedStep garden start start next (joinedRefl garden start) touching)
        (walkJoined garden next rest finish onward)

--| A chain of touching plots is reachable in the graph of plots.
theorem chainReachable ∀ (garden: Garden) (start: Position) (chain: List Position) (finish: Position)
    (same: isChain garden start chain finish = True):
    garden.plotGraph.Reachable [start] finish :=
  match chain, same with
    | [], same => rewrite same.read then Graph.reachableSource garden.plotGraph [finish] finish (Inl byComputing)
    | [next, ..rest], Both step chained =>
      let edge := (plotGraphEdge garden start next 1).backward (step, byComputing)
      Graph.reachableTrans garden.plotGraph
        [start]
        next
        finish
        (start, [(next, 1)], Inl byComputing, edge, byComputing)
        (chainReachable garden next rest finish chained)

--| The plots reachable from `plot` in the graph of plots are those joined to
--| it.
theorem plotGraphReachable ∀ (garden: Garden) (plot other: Position):
    (garden.plotGraph.Reachable [plot] other) ↔ (Joined garden plot other) :=
  {
    forward = reached =>
      let (source, path, member, walked) := reached
      let same: source = plot := match member with
        | Inl here => here.flipped
        | Inr none => none.impossible
      walkJoined garden plot path other (rewrite <- same then walked),
    backward = joined => Exists.elim joined (chain chained => chainReachable garden plot chain other chained)
  }

--| The plots listed from `plot` in the graph of plots are those joined to it.
theorem listedJoined ∀ (garden: Garden) (plot other: Position):
    (other ∈ (garden.plotGraph.reachable [plot]).toList) ↔ (Joined garden plot other) :=
  calc (other ∈ (garden.plotGraph.reachable [plot]).toList)
    _ ↔ (other ∈ garden.plotGraph.reachable [plot]) := Set.memToList (garden.plotGraph.reachable [plot]) other
    _ ↔ (garden.plotGraph.Reachable [plot] other) := Graph.reachableIff garden.plotGraph [plot] other
    _ ↔ (Joined garden plot other) := plotGraphReachable garden plot other

--| From a plot growing `plant`, the region of the plots reachable from it.
theorem regionOfIsRegion ∀ (garden: Garden) (start: Position) (plant: Char)
    (grows: garden.plantAt start = Some plant):
    IsRegion garden start (garden.regionOf start) :=
  rewrite Garden.regionOf.eq.some garden start plant grows then listedJoined garden start

theorem regionOfDistinct ∀ (garden: Garden) (start: Position): List.Distinct (garden.regionOf start).plots :=
  match grows: garden.plantAt start with
    | Some _ => Set.toListDistinct (garden.plotGraph.reachable [start])
    | None => Trivial
