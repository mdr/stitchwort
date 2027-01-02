--| The order `mk` prints: (a) to (d) and (f).
namespace Mk.Proofs
import Mk (..)
import Mk.Spec (..)
import Std (List, Map, Option, Set, Text)

theorem soundEmpty ∀ (graph: Graph): Sound graph Done.empty := {
  noted = name => { forward = member => (match member with | ()), backward = none => none.impossible },
  targets = _ none => none.impossible,
  layered = ()
}

theorem targetsAreTargets ∀ (graph: Graph): graph.targets ⊆ graph := name member =>
  (Map.memKeys graph name).forward ((Set.containsFromListIff graph.keys name).forward member)

theorem planWalks ∀ (graph: Graph) (target: Text) (done: Done)
    (ran: graph.plan target = Finished done):
    Walks graph graph.targets [target] Done.empty done :=
  walkWalks graph graph.targets [] [target] Done.empty (targetsAreTargets graph) (soundEmpty graph) done ran

--| Where a name stands in the order, seen from the other end.
theorem Layered.reversed ∀ (graph: Graph) (names before after: List Text) (name: Text)
    (layered: Layered graph names)
    (split: names.reverse = before ++ [name, ..after]):
    name ∉ before ∧ (∀ (need ∈ graph.needs name) => need ∈ graph → need ∈ before) :=
  let turned: names = after.reverse ++ [name, ..before.reverse] := calc names
    _ = names.reverse.reverse := (List.reverseReverse names).flipped
    _ = (before ++ [name, ..after]).reverse := rewrite split
    _ = [name, ..after].reverse ++ before.reverse := List.reverseAppend before [name, ..after]
    _ = after.reverse ++ [name, ..before.reverse] := List.reverseConsAppend name after before.reverse
  let (fresh, below) := Layered.split graph after.reverse name before.reverse (rewrite <- turned then layered)
  (
    member => fresh ((List.memReverse name before).backward member),
    need listed target => (List.memReverse need before).forward (below need listed target)
  )

--| (a) Everything stands after the targets that it needs.
theorem orderAfterNeeds ∀ (graph: Graph) (target: Text) (done: Done)
    (ran: graph.plan target = Finished done):
    AfterNeeds graph done.order :=
  before after name split =>
    (Layered.reversed graph done.names before after name (planWalks graph target done ran).sound.layered split).right

--| (b) No name stands in the order twice.
theorem orderNoneTwice ∀ (graph: Graph) (target: Text) (done: Done)
    (ran: graph.plan target = Finished done):
    NoneTwice done.order :=
  before after name split =>
    (Layered.reversed graph done.names before after name (planWalks graph target done ran).sound.layered split).left

--| (c) Everything in the order is the target or needed by it.
theorem orderOnlyNeeded ∀ (graph: Graph) (target: Text) (done: Done)
    (ran: graph.plan target = Finished done):
    OnlyNeeded graph target done.order :=
  name member =>
    match (planWalks graph target done ran).adds name ((List.memReverse name done.names).forward member) with
      | Inl none => none.impossible
      | Inr (_, _, Inl same, how) => rewrite same then how
      | Inr (_, _, Inr none, _) => none.impossible

theorem finishedHasAll ∀ (graph: Graph) (target: Text) (done: Done)
    (ran: graph.plan target = Finished done) (name: Text)
    (isTarget: name ∈ graph)
    (needed: name = target ∨ Needs graph target name):
    name ∈ done.names :=
  let walks := planWalks graph target done ran
  match needed with
    | Inl same => walks.covers name (Inl same.flipped) isTarget
    | Inr way =>
      let first := walks.covers target (Inl byComputing) (needyIsTarget graph way)
      Layered.closed graph done.names walks.sound.layered way first isTarget

--| (d) The target and everything it needs are in the order, if they have a
--| rule.
theorem orderAllNeeded ∀ (graph: Graph) (target: Text) (done: Done)
    (ran: graph.plan target = Finished done):
    AllNeeded graph target done.order :=
  name isTarget needed =>
    (List.memReverse name done.names).backward (finishedHasAll graph target done ran name isTarget needed)

--| (f) Where no cycle is reported, neither the target nor anything it needs
--| needs itself.
theorem finishedNoCycle ∀ (graph: Graph) (target: Text) (done: Done)
    (ran: graph.plan target = Finished done):
    NoCycleUnder graph target :=
  name needed way =>
    let member := finishedHasAll graph target done ran name (needyIsTarget graph way) needed
    Layered.acyclic graph done.names (planWalks graph target done ran).sound.layered name member way

--| The same for `mk cycles`: with no cycle reported, no name needs itself.
theorem noCycleAnywhere ∀ (graph: Graph) (quiet: graph.cycle = None) (name: Text): ¬(Needs graph name name) := way =>
  match ran: walk graph graph.targets [] graph.keys Done.empty with
    | Finished done =>
      let walks :=
        walkWalks graph graph.targets [] graph.keys Done.empty (targetsAreTargets graph) (soundEmpty graph) done ran
      let isTarget := needyIsTarget graph way
      let member := walks.covers name ((Map.memKeys graph name).backward isTarget) isTarget
      Layered.acyclic graph done.names walks.sound.layered name member way
