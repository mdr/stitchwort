-- As the formatter leaves it: the line is broken inside the bound `outcomes policy pauses jobs`, not at a `=>`.
import Std (Bool, List, Nat)

def outcomes (policy: Bool) (pauses: Nat) (jobs: List Nat): List Nat := if policy then jobs else [pauses]

def SucceedsIfItCan: Prop :=
  ∀ (policy: Bool) (pauses: Nat) (jobs: List Nat) => ∀ (outcome ∈ outcomes policy pauses jobs) => (outcome + pauses
    < 100 + pauses + 20)
    = True
    ↔ outcome < 100 + 10 + 10
