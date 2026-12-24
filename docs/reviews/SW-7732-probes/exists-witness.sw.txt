import Std (Nat, Bool, List, Option, Exists, Decidable)

-- an existence whose witness is a proof: opened by `cases`
theorem viaCases ∀ (p: Prop) (q: p → Prop) (k: p) (e: ∃ (h: p) => q h): q k := cases

-- the same by hand: rule I makes `q h` the goal `q k`
theorem byHand ∀ (p: Prop) (q: p → Prop) (k: p) (e: ∃ (h: p) => q h): q k := match e with
  | Witness h fact => fact
