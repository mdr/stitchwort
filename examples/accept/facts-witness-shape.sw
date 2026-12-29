-- SW-8548: the shape of a side of `∃ x => …` fixes `x` where no fact does.

theorem shape ∀ (k: Nat): ∃ (x: Nat) => Some k = Some x := byFacts

theorem withRest ∀ (p: Nat → Prop) (k: Nat) (known: Prop) (gives: known → p k) (have: known):
    ∃ (x: Nat) => Some k = Some x ∧ p x :=
  byFacts

theorem variable ∀ (k: Nat): ∃ (x: Nat) => k = x := byFacts
