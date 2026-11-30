import Std (Bool, List, Nat)

theorem late ∀ (x: Nat) (less: x < 3): x < 3 :=
  let small := n => n < 3
  let asProp: small x := less
  asProp
