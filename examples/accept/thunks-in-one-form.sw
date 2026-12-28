-- `() => e` is the plain lambda `_ => e` with a type expected of it and
-- without, so two thunks of the same body are equal by computing (SW-8993).
import Std (Nat, State)

def three (n: Nat): Nat := n

theorem both ∀ (n: Nat): (() => three n) = (() => three n) := byComputing

theorem oneTyped ∀ (n: Nat): (() => three n) = ((() => three n): () → Nat) := byComputing

theorem otherTyped ∀ (n: Nat): ((() => three n): () → Nat) = (() => three n) := byComputing

theorem ofUnit ∀ (u: ()): (() => u) = (() => u) := byComputing

theorem performing ∀ (n: Nat):
    (() => (State.put n; State.get ())) = ((() => (State.put n; State.get ())): () → {State Nat} Nat) :=
  byComputing
