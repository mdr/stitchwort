--| What `mk` promises, in terms of one relation: what needs what.
namespace Mk.Spec
import Mk (..)
import Std (List, Set, Text)

--| `name` needs `other`, directly or not: its rule lists it, or lists
--| something that needs it.
type Needs (graph: Graph): (name other: Text) → Prop =
  | Directly (name other: Text) (listed: other ∈ graph.needs name): Needs graph name other
  | Through
      (name middle other: Text)
      (listed: middle ∈ graph.needs name)
      (more: Needs graph middle other): Needs graph name other

--| (a) Wherever a name stands in `order`, the targets its rule lists stand
--| before it.
def AfterNeeds (graph: Graph) (order: List Text): Prop :=
  ∀ (before after: List Text) (name: Text) => order = before ++ [name, ..after]
    → ∀ (need ∈ graph.needs name) => need ∈ graph → need ∈ before

--| (b) No name stands in `order` twice: what is before a name doesn't hold it.
def NoneTwice (order: List Text): Prop :=
  ∀ (before after: List Text) (name: Text) => order = before ++ [name, ..after] → name ∉ before

--| (c) Everything in `order` is `target` or needed by it.
def OnlyNeeded (graph: Graph) (target: Text) (order: List Text): Prop :=
  ∀ (name ∈ order) => name = target ∨ Needs graph target name

--| (d) `target` and everything it needs are in `order`, if they have a rule.
def AllNeeded (graph: Graph) (target: Text) (order: List Text): Prop :=
  ∀ (name ∈ graph) => name = target ∨ Needs graph target name → name ∈ order

--| Each of `names` needs the next, and the last needs `back`.
def LeadsTo (graph: Graph) (back: Text): (names: List Text) → Prop
  | [] => Void
  | [last] => back ∈ graph.needs last
  | [name, next, ..rest] => next ∈ graph.needs name ∧ LeadsTo graph back [next, ..rest]

--| (e) Each of `names` needs the next, and the last needs the first.
def IsCycle (graph: Graph) (names: List Text): Prop :=
  ∃ (first: Text) (rest: List Text) => names = [first, ..rest] ∧ LeadsTo graph first [first, ..rest]

--| `name` has to be rebuilt: it is phony, it doesn't exist, or is older than something its
--| rule lists, or its rule lists something that has to be rebuilt.
type OutOfDate (graph: Graph) (stamps: Stamps) (phony: Set Text): (name: Text) → Prop =
  | IsPhony (name: Text) (isPhony: name ∈ phony): OutOfDate graph stamps phony name
  | DoesNotExist (name: Text) (absent: stamps.get name = None): OutOfDate graph stamps phony name
  | IsOlder
      (name need: Text)
      (listed: need ∈ graph.needs name)
      (made changed: Nat)
      (madeAt: stamps.get name = Some made)
      (changedAt: stamps.get need = Some changed)
      (older: made < changed): OutOfDate graph stamps phony name
  | NeedsStale
      (name need: Text)
      (listed: need ∈ graph.needs name)
      (stale: OutOfDate graph stamps phony need): OutOfDate graph stamps phony name

--| (f) Neither `target` nor anything it needs needs itself.
def NoCycleUnder (graph: Graph) (target: Text): Prop :=
  ∀ (name: Text) => name = target ∨ Needs graph target name → ¬(Needs graph name name)

--| (g) Of `target` and what it needs, whatever has a rule and is not in
--| `listed` is up to date.
def OthersUpToDate (graph: Graph) (stamps: Stamps) (phony: Set Text) (target: Text) (listed: List Text): Prop :=
  ∀ (name ∈ graph) => name = target ∨ Needs graph target name → name ∉ listed → ¬(OutOfDate graph stamps phony name)

--| (h) No two of `group` need each other.
def Independent (graph: Graph) (group: List Text): Prop := ∀ (one other ∈ group) => ¬(Needs graph one other)
