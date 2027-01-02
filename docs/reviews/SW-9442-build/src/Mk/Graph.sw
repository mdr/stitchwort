--| What needs what, and the walk that puts it in order.
namespace Mk
import Std (List, Map, Set, Text)

--| What each target needs. Only a name that has a rule is a key.
type Graph = Map Text (List Text)

--| What `name` needs, as its rule lists it; nothing for a name without a rule.
def Graph.needs (graph: Graph) (name: Text): List Text := graph.getOr name []

--| The targets that are finished: `names` newest first, and `seen` the same
--| names as a set.
type Done = { names: List Text, seen: Set Text }

def Done.empty: Done := { names = [], seen = Set.empty }

def Done.add (done: Done) (name: Text): Done := { names = [name, ..done.names], seen = done.seen.insert name }

--| The targets in the order to build them.
def Done.order (done: Done): List Text := done.names.reverse

type Walked = | Finished (done: Done) | Looped (cycle: List Text)

--| The part of `path` from `name` on, turned round: `path` is newest first.
def closing (name: Text) (path after: List Text): List Text := match path with
  | [] => after
  | [step, ..rest] => if step == name then [step, ..after] else closing name rest [step, ..after]

--| Finishes every target of `todo`, each after all it needs. `path` is the way
--| down to here, newest first, and `open` the targets that are not on it. A
--| name without a rule is a source: there is nothing to do for it.
def walk (graph: Graph) (open: Set Text) (path todo: List Text) (done: Done): Walked
    decreasing (open.size, todo.length)
:=
  match todo with
    | [] => Finished done
    | [name, ..rest] =>
      if name ∈ done.seen then walk graph open path rest done
      else if present: name ∈ open then
        let fewer := Set.removeSmaller open name present
        match walk graph (open.remove name) [name, ..path] (graph.needs name) done with
          | Looped cycle => Looped cycle
          | Finished inner => walk graph open path rest (inner.add name)
      else if name ∈ graph then Looped (closing name path [])
      else walk graph open path rest done

def Graph.targets (graph: Graph): Set Text := graph.keys.toSet

--| Everything `target` needs and `target` itself, or a cycle among them.
def Graph.plan (graph: Graph) (target: Text): Walked := walk graph graph.targets [] [target] Done.empty

--| A cycle anywhere in the file.
def Graph.cycle (graph: Graph): Option (List Text) := match walk graph graph.targets [] graph.keys Done.empty with
  | Looped cycle => Some cycle
  | Finished _ => None
