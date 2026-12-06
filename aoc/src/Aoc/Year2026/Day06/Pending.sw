--| Stand-ins for std additions in progress: `Map.fromUndirectedEdges` (SW-6132) and `Nat.sqrt` (SW-6130).
--| Delete this file when they land, and switch the call sites to them.
namespace Aoc.Year2026.Day06
import Std (List, Map, Nat, Set)

def fromUndirectedEdges [auto ord: Ord v] (edges: List (v, v)): Map v (Set v) :=
  edges.foldLeft Map.empty (connections (from, to) =>
    connections.insertWith from (Set.singleton to) Set.union |> .insertWith to (Set.singleton from) Set.union)

def sqrt (n: Nat): Nat := Nat.partitionPoint 0 (n + 1) (root => root * root <= n) - 1
