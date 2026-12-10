-- `byFacts` takes apart a constructor equation on a field that is a type
-- (an erased field) as on any other field: `MkH Bool = MkH Nat` gives
-- `Bool = Nat`, and what follows from it.

type H: Type 1 = | MkH (t: Type)

theorem fromField ∀ (h: MkH Bool = MkH Nat): Bool = Nat := byFacts

theorem flippedField ∀ (h: MkH Bool = MkH Nat): Nat = Bool := byFacts
