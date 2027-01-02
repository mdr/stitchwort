--| The finished targets as the proofs see them: newest first, each with all it
--| needs in the rest of the list.
namespace Mk.Proofs
import Mk (..)
import Mk.Spec (..)
import Std (List, Map, Option, Text)

def Layered (graph: Graph): (names: List Text) → Prop
  | [] => Unit
  | [name, ..rest] => name ∉ rest ∧ (∀ (need ∈ graph.needs name) => need ∈ graph → need ∈ rest) ∧ Layered graph rest

theorem listedByTarget ∀ (graph: Graph) (name need: Text) (listed: need ∈ graph.needs name): name ∈ graph :=
  match found: graph.get name with | Some _ => Map.containsOfGet graph name _ found

theorem needyIsTarget ∀ (graph: Graph) [name other: Text] (way: Needs graph name other): name ∈ graph := match way with
  | Directly _ _ listed => listedByTarget graph _ _ listed
  | Through _ _ _ listed _ => listedByTarget graph _ _ listed

theorem Layered.direct ∀ (graph: Graph) (names: List Text)
    (layered: Layered graph names) (name need: Text)
    (member: name ∈ names)
    (listed: need ∈ graph.needs name)
    (target: need ∈ graph):
    need ∈ names :=
  match names, member with
    | [_, .._], Inl same => Inr (layered.right.left need (rewrite same then listed) target)
    | [_, ..rest], Inr later => Inr (Layered.direct graph rest layered.right.right name need later listed target)

theorem Layered.closed ∀ (graph: Graph) (names: List Text)
    (layered: Layered graph names) [name need: Text]
    (way: Needs graph name need)
    (member: name ∈ names)
    (target: need ∈ graph):
    need ∈ names :=
  match way with
    | Directly _ _ listed => Layered.direct graph names layered _ _ member listed target
    | Through _ _ _ listed more =>
      Layered.closed graph names layered more
        (Layered.direct graph names layered _ _ member listed (needyIsTarget graph more))
        target

--| (f), for a layered list.
theorem Layered.acyclic ∀ (graph: Graph) (names: List Text)
    (layered: Layered graph names) (name: Text)
    (member: name ∈ names):
    ¬(Needs graph name name) :=
  match names, member with
    | [_, ..rest], Inr later => Layered.acyclic graph rest layered.right.right name later
    | [first, ..rest], Inl same => way =>
      let (fresh, below, lower) := layered
      match way with
        | Directly _ _ listed =>
          fresh (rewrite same then below _ (rewrite same then listed) (listedByTarget graph _ _ listed))
        | Through _ _ _ listed more =>
          let under := below _ (rewrite same then listed) (needyIsTarget graph more)
          fresh (rewrite same then Layered.closed graph rest lower more under (listedByTarget graph _ _ listed))

theorem Layered.split ∀ (graph: Graph) (newer: List Text) (name: Text) (older: List Text)
    (layered: Layered graph (newer ++ [name, ..older])):
    name ∉ older ∧ (∀ (need ∈ graph.needs name) => need ∈ graph → need ∈ older) :=
  match newer with
    | [] => (layered.left, layered.right.left)
    | [_, ..rest] => Layered.split graph rest name older layered.right.right
