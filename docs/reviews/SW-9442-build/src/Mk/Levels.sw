--| Groups of targets that can be built at the same time.
namespace Mk
import Std (List, Map, Nat, Text)

--| One more than the highest level among `needs`, or 0 if none has one.
def above (levels: Map Text Nat) (needs: List Text): Nat := match needs with
  | [] => 0
  | [need, ..rest] =>
    match levels.get need with
      | Some level => Nat.max (level + 1) (above levels rest)
      | None => above levels rest

--| The level of each target of `names`, which is newest first.
def levelsAmong (graph: Graph): (names: List Text) → Map Text Nat
  | [] => Map.empty
  | [name, ..rest] =>
    let levels := levelsAmong graph rest
    levels.insert name (above levels (graph.needs name))

--| The targets by level, the ones to build first first.
def Done.levels (done: Done) (graph: Graph): List (List Text) :=
  let levels := levelsAmong graph done.names
  done.order.groupBy (name => levels.getOr name 0) |> .values |> .map .toList
