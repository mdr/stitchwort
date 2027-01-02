-- `cases` splits a field first, `slot.kind`, and the record later. What the
-- field was found to be then says what the record's own variable is, in the goal
-- and the facts (SW-9397).
import Std (Bool, Int, List, Nat, Option)

type Kind = | Numbers | Truths

type Slot = { kind: Kind, sure: Bool }

type Held = { slot: Slot, size: Nat }

type Sized = { size: Nat, kind: Kind }

type Maybe = { held: Option Kind, count: Nat }

theorem partsSure ∀ (slot other: Slot) (kind: Kind)
    (kinds: (slot.kind == other.kind) = True)
    (same: { kind, sure = True } = { slot | sure = slot.sure && other.sure }):
    slot = { kind, sure = True } ∧ other = { kind, sure = True } :=
  cases

-- One record.
theorem one ∀ (slot: Slot)
    (is: (slot.kind == Numbers) = True)
    (sure: slot.sure = True):
    slot = { kind = Numbers, sure = True } :=
  cases

-- The equations the other way round.
theorem turned ∀ (slot other: Slot) (kind: Kind)
    (kinds: True = (slot.kind == other.kind))
    (same: { slot | sure = slot.sure && other.sure } = { kind, sure = True }):
    { kind, sure = True } = slot ∧ { kind, sure = True } = other :=
  cases

-- A record in a record.
theorem nested ∀ (a b: Held) (kind: Kind)
    (kinds: (a.slot.kind == b.slot.kind) = True)
    (same: { kind, sure = True } = { a.slot | sure = a.slot.sure && b.slot.sure }):
    a.slot = { kind, sure = True } ∧ b.slot = { kind, sure = True } :=
  cases

-- A tuple.
theorem pair ∀ (a b: (Kind, Bool)) (kind: Kind)
    (kinds: (a.fst == b.fst) = True)
    (same: (kind, True) = (a.fst, a.snd && b.snd)):
    a = (kind, True) ∧ b = (kind, True) :=
  cases

-- A field that is an `Option`, whose value is a variable in every case.
theorem maybe ∀ (a b: Maybe) (kind: Kind)
    (is: (a.held == b.held) = True)
    (same: Some kind = a.held):
    a.held = Some kind ∧ b = { held = Some kind, count = b.count } :=
  cases

-- A number beside the field.
theorem sized ∀ (a b: Sized) (n: Nat)
    (is: (a.kind == b.kind) = True)
    (sizes: a.size = b.size)
    (same: { size = n, kind = Truths } = { a | size = b.size }):
    a = { size = n, kind = Truths } ∧ b = { size = n, kind = Truths } :=
  cases
