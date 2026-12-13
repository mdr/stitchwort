--| The program's regions are the map's regions, each once: every list in
--| `regions` is the region of one of its plots (`regionsAreRegions`), and
--| every plot is in exactly one of them (`inOneRegion`). Both are the facts
--| about components of the symmetric graph of plots (`plotGraphSymmetric`).

namespace Aoc.Year2024.Day12.Proofs
import Aoc.Year2024.Day12 (..)
import Aoc.Common (Position)
import Aoc.Year2024.Day12.Spec (..)
import Std (Bool, Eq, Exists, Graph, Iff, List, Map, Nat, Option, Set)

--| Every position on the list grows a plant.
theorem positionsGrow ∀ (garden: Garden) (position: Position)
    (member: position ∈ garden.positions):
    Exists Char (plant => garden.plantAt position = Some plant) :=
  let contains := (Map.memKeys garden.plots position).forward member
  match grows: garden.plantAt position with | Some plant => Witness plant byComputing

--| The regions containing `position`.
def regionsWith (regions: List Region) (position: Position): Nat := regions.count (.contains position)

--| "Each garden plot" is in exactly one of the program's regions.
theorem inOneRegion ∀ (garden: Garden) (position: Position) (plant: Char)
    (grows: garden.plantAt position = Some plant):
    regionsWith garden.regions position = 1 :=
  let components := garden.plotGraph.components
  let counted: regionsWith garden.regions position = components.count (component => position ∈ component) :=
    Eq.trans
      (List.countMap components (.contains position) (component => ({ plots = component.toList }: Region)))
      (List.countCongMem components _ (component => position ∈ component) (component member =>
        Bool.eqOfIff _ _ (Iff.trans (List.memContains component.toList position) (Set.memToList component position))))
  Eq.trans counted
    (Graph.componentsOnce garden.plotGraph
      (plotGraphSymmetric garden)
      position
      (garden.positionsComplete position plant grows))

--| Each of the program's regions is a region of the map, its plots listed
--| once, and holds a plot.
theorem regionsAreRegions ∀ (garden: Garden) (region: Region)
    (member: region ∈ garden.regions):
    Exists Position (start =>
      (Exists Char (plant => garden.plantAt start = Some plant))
        ∧ ((IsRegion garden start region) ∧ (List.Distinct region.plots))) :=
  let (component, found, same) :=
    List.memMapElim (component => ({ plots = component.toList }: Region)) region garden.plotGraph.components member
  let (start, listed, holds) := Graph.componentsReachable garden.plotGraph component found
  let isRegion: IsRegion garden start { plots = component.toList } := other =>
    calc (other ∈ component.toList)
      _ ↔ (other ∈ component) := Set.memToList component other
      _ ↔ (garden.plotGraph.Reachable [start] other) := holds other
      _ ↔ (Joined garden start other) := plotGraphReachable garden start other
  (start, positionsGrow garden start listed, rewrite <- same then (isRegion, Set.toListDistinct component))
