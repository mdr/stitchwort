namespace Probe.Machine

import Probe.Emit (Emit)

type Step = | Halt | Fault | Next (after: Nat)
type Outcome = | Finished | Faulted | OutOfFuel

-- A toy machine: counts down, printing the even numbers.
def step (n: Nat): {Emit Nat} Step := match n with
  | Zero => Halt
  | Succ m =>
    if m % 2 == 0 then Emit.emit m else ()
    Next m

def run (machine: Nat): (fuel: Nat) → {Emit Nat} Outcome
  | Zero => OutOfFuel
  | Succ fuel =>
    match step machine with
      | Halt => Finished
      | Fault => Faulted
      | Next after => run after fuel

def output (machine: Nat): Option (List Nat) := match Emit.toList (() => run machine 100) with
  | (Finished, printed) => Some printed
  | _ => None

test "output" := output 7 == Some [6, 4, 2, 0]
