--| (e) A cycle that is reported is one.
namespace Mk.Proofs
import Mk (..)
import Mk.Spec (..)
import Std (List, Map, Option, Set, Text)

--| The way down to `next`, newest first: the first of `path` needs `next`, and
--| each needs the one before it.
def Trail (graph: Graph) (next: Text): (path: List Text) → Prop
  | [] => Unit
  | [step, ..rest] => next ∈ graph.needs step ∧ Trail graph step rest

--| What `closing` has gathered: nothing yet, or a way from `next` back to
--| `name`.
def Gathered (graph: Graph) (name next: Text) (after: List Text): Prop := match after with
  | [] => next = name
  | [first, .._] => first = next ∧ LeadsTo graph name after

theorem closingIsCycle ∀ (graph: Graph) (name next: Text) (path after: List Text)
    (trail: Trail graph next path)
    (gathered: Gathered graph name next after)
    (member: name ∈ path):
    IsCycle graph (closing name path after) :=
  match path with
    | [step, ..rest] =>
      let (needed, above) := trail
      let more: LeadsTo graph name [step, ..after] := match after with
        | [] => rewrite <- gathered then needed
        | [first, ..others] => (rewrite gathered.left then needed, gathered.right)
      match here: step == name with
        | True => (step, after, byComputing, rewrite <- here.read at more then more)
        | False =>
          let further: name ∈ rest := match member with
            | Inl same => (here.read same).impossible
            | Inr later => later
          closingIsCycle graph name step rest [step, ..after] above (byComputing, more) further

theorem sameCycle ∀ [one other: List Text] (same: Looped one = Looped other): one = other := cases

theorem walkCycles ∀ (graph: Graph) (open: Set Text) (path todo: List Text) (done: Done)
    (apart: ∀ (name ∈ graph) => name ∈ open ∨ name ∈ path)
    (trail: ∀ (next ∈ todo) => Trail graph next path):
    ∀ (cycle: List Text) => walk graph open path todo done = Looped cycle → IsCycle graph cycle :=
  match induct (walk graph open path todo done) with
    | eq1 open path done => cycle ran => (match ran with | ())
    | eq2IfTrue open path done name rest h1 ih => ih apart (next member => trail next (Inr member))
    | eq2IfFalseIfTrueLooped open path done name rest h1 present found isLooped ih => cycle ran =>
      rewrite <- sameCycle ran then
        ih
          (other target =>
            match same: other == name with
              | True => Inr (Inl same.read.flipped)
              | False =>
                match apart other target with
                  | Inl free => Inl (rewrite Set.containsRemoveOther open name other same.read then free)
                  | Inr above => Inr (Inr above))
          (next listed => (listed, trail name (Inl byComputing)))
          found
          isLooped
    | eq2IfFalseIfTrueFinished open path done name rest h1 present inner isFinished ih1 ih2 =>
      ih2 apart (next member => trail next (Inr member))
    | eq2IfFalseIfFalseIfTrue open path done name rest h1 notPresent h2 => cycle ran =>
      let onPath: name ∈ path := match apart name h2 with
        | Inl free => (notPresent.read (free: name ∈ open).read).impossible
        | Inr above => above
      rewrite <- sameCycle ran then
        closingIsCycle graph name name path [] (trail name (Inl byComputing)) byComputing onPath
    | eq2IfFalseIfFalseIfFalse open path done name rest h1 notPresent h2 ih =>
      ih apart (next member => trail next (Inr member))

theorem allOpen ∀ (graph: Graph): ∀ (name ∈ graph) => name ∈ graph.targets ∨ name ∈ [] := name target =>
  Inl ((Set.containsFromListIff graph.keys name).backward ((Map.memKeys graph name).backward target))

--| (e) The cycle reported for a target is one.
theorem planCycle ∀ (graph: Graph) (target: Text) (cycle: List Text)
    (ran: graph.plan target = Looped cycle):
    IsCycle graph cycle :=
  walkCycles graph graph.targets [] [target] Done.empty (allOpen graph) (_ _ => ()) cycle ran

--| (e) The cycle that `mk cycles` prints is one.
theorem cycleIsCycle ∀ (graph: Graph) (cycle: List Text) (ran: graph.cycle = Some cycle): IsCycle graph cycle :=
  match walked: walk graph graph.targets [] graph.keys Done.empty with
    | Looped found =>
      let same: found = cycle := Option.someInjective ran
      walkCycles graph graph.targets [] graph.keys Done.empty
        (allOpen graph)
        (_ _ => ())
        cycle
        (rewrite <- same then walked)
