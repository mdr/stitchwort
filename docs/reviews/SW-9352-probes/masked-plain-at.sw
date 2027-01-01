-- A neighbour: `rewrite … at` with no `match` before it.
import Std (List, Nat)
theorem swap ∀ (f: Nat → List Nat) (x y z: Nat) (is: f x = [y]) (has: z ∈ f x): z = y :=
  rewrite is at has then
    match has with
      | Inl same => (3: Nat)
      | Inr no => cases
