-- A record type given its first argument only isn't a function of the other, as a
-- `def` is. The error writes the lambda (SW-9359).
-- expect-error: E-ARITY
import Std (List, Nat)

type Near (one other: Nat): Prop = { close: other ≤ one + 1 }

theorem near ∀ (items: List Nat) (all: List.All (Near 3) items): List.All (other => Near 3 other) items := all

-- An argument that uses the parameter's name has the lambda take another.
theorem nearNext ∀ (other: Nat) (items: List Nat)
    (all: List.All (Near (other + 1)) items):
    List.All (other2 => Near (other + 1) other2) items :=
  all
