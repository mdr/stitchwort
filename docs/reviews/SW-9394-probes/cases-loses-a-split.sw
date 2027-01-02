-- True by looking at the two kinds: 4 cases. `cases` stops in the case where
-- both are Numbers, showing the goal with the kinds still as variables.
import Std (Bool)

type Kind = | Numbers | Truths

type Slot = { kind: Kind, sure: Bool }

theorem partsSure ∀ (slot other: Slot) (kind: Kind)
    (kinds: (slot.kind == other.kind) = True)
    (same: { kind, sure = True } = { slot | sure = slot.sure && other.sure }):
    slot = { kind, sure = True } ∧ other = { kind, sure = True } :=
  cases

theorem byHand ∀ (slot other: Slot) (kind: Kind)
    (kinds: (slot.kind == other.kind) = True)
    (same: { kind, sure = True } = { slot | sure = slot.sure && other.sure }):
    slot = { kind, sure = True } ∧ other = { kind, sure = True } :=
  match slot, other with
    | { kind = Numbers, sure = True }, { kind = Numbers, sure = True } => cases
    | { kind = Truths, sure = True }, { kind = Truths, sure = True } => cases
