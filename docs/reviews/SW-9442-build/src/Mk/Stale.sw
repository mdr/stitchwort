--| What is out of date, and why.
namespace Mk
import Std (List, Map, Set, Text)

--| When each thing that exists was last changed.
type Stamps = Map Text Nat

type Reason = | Phony | Missing | Older (need: Text) | Rebuilt (need: Text)

--| Whether `need` was changed after `made`.
def Stamps.newer (stamps: Stamps) (made: Nat) (need: Text): Bool := match stamps.get need with
  | Some changed => made < changed
  | None => False

--| Why `name` is out of date, if it is, when `stale` holds the targets among
--| its needs that are. A phony need, or one that doesn't exist, counts as
--| rebuilt.
def reasonFor (graph: Graph) (stamps: Stamps) (phony: Set Text) (stale: Map Text Reason) (name: Text): Option Reason :=
  if name ∈ phony then Some Phony
  else
    match stamps.get name with
      | None => Some Missing
      | Some made =>
        match (graph.needs name).find (need => need ∈ stale || need ∉ stamps || need ∈ phony) with
          | Some need => Some (Rebuilt need)
          | None => (graph.needs name).find (stamps.newer made) |> .map Older

--| The targets of `names` that are out of date. `names` is newest first, so
--| what a target needs is in the rest of the list.
def staleAmong (graph: Graph) (stamps: Stamps) (phony: Set Text): (names: List Text) → Map Text Reason
  | [] => Map.empty
  | [name, ..rest] =>
    let stale := staleAmong graph stamps phony rest
    match reasonFor graph stamps phony stale name with
      | Some reason => stale.insert name reason
      | None => stale

def Done.stale (done: Done) (graph: Graph) (stamps: Stamps) (phony: Set Text): List Text :=
  let stale := staleAmong graph stamps phony done.names
  done.order.filter (name => name ∈ stale)

--| The reasons from `name` down to one that needs no other. `names` is newest
--| first.
def reasons (stale: Map Text Reason) (name: Text): (names: List Text) → List (Text, Reason)
  | [] => []
  | [here, ..rest] =>
    if here == name then
      match stale.get here with
        | None => []
        | Some (Rebuilt need) => [(here, Rebuilt need), ..reasons stale need rest]
        | Some reason => [(here, reason)]
    else reasons stale name rest

def Done.why (done: Done) (graph: Graph) (stamps: Stamps) (phony: Set Text) (target: Text): List (Text, Reason) :=
  reasons (staleAmong graph stamps phony done.names) target done.names

--| The needs that have no rule, aren't phony and don't exist, each with what needs it.
def Done.lost (done: Done) (graph: Graph) (stamps: Stamps) (phony: Set Text): List (Text, Text) :=
  [ for name in done.order,
        need in graph.needs name,
        if need ∉ graph && (need ∉ stamps) && (need ∉ phony) =>
    (need, name) ]
