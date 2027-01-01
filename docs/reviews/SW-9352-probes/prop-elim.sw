-- `small` is a proof, but the message calls it data.
import Std (Nat)
type Cut (all: Nat): Prop = { part: Nat, small: part ≤ all }
theorem smaller ∀ (all: Nat) (cut: Cut all): 0 ≤ all :=
  let small := cut.small
  byComputing
