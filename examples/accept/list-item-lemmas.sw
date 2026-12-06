-- Lemmas about the items a list literal can hold: a guarded item
-- (`if c => x`, an optional singleton) and an option spread (`..opt`).
import Std (Eq, List, Option)

theorem guardedItemMember ∀ (c: Bool) (h: c = True) (x: Nat): x ∈ [1, if c => x] :=
  Inr ((List.memIfSingleton c x x).backward (Both h byComputing))

theorem guardedItemLength ∀ (c: Bool) (x: Nat): List.length [1, if c => x] = 1 + (if c then 1 else 0) :=
  Eq.cong Succ (List.lengthIfSingleton c x)

theorem optionSpreadMember ∀ (opt: Option Nat) (h: opt = Some 7): 7 ∈ [1, ..opt] :=
  Inr ((Option.memToList opt 7).backward h)
