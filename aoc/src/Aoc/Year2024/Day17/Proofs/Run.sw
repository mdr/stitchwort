--| Runs: a run that finishes is a halting run of the puzzle's computer with
--| the same output (`runHalts`, `outcomeHalts`), and more fuel never changes
--| a finished run (`runMoreFuel`). A run's output is what it emits, collected
--| by `Emit.toList`.

namespace Aoc.Year2024.Day17.Proofs
import Aoc.Year2024.Day17 (..)
import Aoc.Year2024.Day17.Spec (..)
import Std (And, Bool, Emit, Eq, Exists, List, Nat, Option, Pair, Void)

def isFinished: Outcome → Bool
  | Finished => True
  | _ => False

theorem faultedNotFinished ∀ (same: Faulted = Finished): Void := Bool.falseNotTrue (Eq.cong isFinished same)

theorem outOfFuelNotFinished ∀ (same: OutOfFuel = Finished): Void := Bool.falseNotTrue (Eq.cong isFinished same)

--| A pair is its two parts.
theorem pairParts ∀ (p: Pair (List Nat) Outcome): p = (p.fst, p.snd) := match p with | (items, ending) => byComputing

--| A finished run that emits `value` and then runs `rest` has output `value`
--| followed by `rest`'s, and `rest` finishes too.
theorem emitSplit ∀ (value: Nat) (rest: () → {Emit Nat} Outcome) (output: List Nat)
    (finished: Emit.toList (() => (Emit.emit value; rest ())) = (output, Finished)):
    ∃ (later: List Nat) => output = [value, ..later] ∧ Emit.toList rest = (later, Finished) :=
  let split := rewrite Emit.toListEmit value rest at finished
  Witness
    (Emit.toList rest).fst
    (Both
      (Eq.flipped (Eq.cong Pair.fst split))
      (Eq.trans (pairParts (Emit.toList rest)) (rewrite Eq.cong Pair.snd split)))

--| The converse: `emit value` before a finished `rest` finishes, with `value`
--| in front of `rest`'s output.
theorem emitJoin ∀ (value: Nat) (rest: () → {Emit Nat} Outcome) (later: List Nat)
    (finished: Emit.toList rest = (later, Finished)):
    Emit.toList (() => (Emit.emit value; rest ())) = ([value, ..later], Finished) :=
  rewrite Emit.toListEmit value rest, finished

--| A run that finishes outputs what a halting run of the puzzle's computer
--| outputs.
theorem runHalts ∀ (program: List Nat) (fuel: Nat) (machine: Machine) (output: List Nat)
    (finished: Emit.toList (() => machine.run program fuel) = (output, Finished)):
    Halts program machine output :=
  match fuel with
    | Zero => Void.impossible (outOfFuelNotFinished (Eq.cong Pair.snd finished))
    | Succ fuel =>
      let matches := stepMatches program machine
      match moved: machine.step program with
        | Fault => Void.impossible (faultedNotFinished (Eq.cong Pair.snd finished))
        | Halt => rewrite Eq.flipped (Eq.cong Pair.fst finished) then Stops machine matches
        | Next after None => Quiet machine after output matches (runHalts program fuel after output finished)
        | Next after (Some value) =>
          match emitSplit value (() => after.run program fuel) output finished with
            | Witness later (Both same inner) =>
              rewrite same then Prints machine after value later matches (runHalts program fuel after later inner)

--| From the start, a finished run's output is a halting run's.
theorem outcomeHalts ∀ (registers: Registers) (program output: List Nat)
    (finished: outcome registers program = (output, Finished)):
    Halts program (start registers) output :=
  runHalts program (fuelFor registers program) (start registers) output finished

--| More fuel finishes the same way.
theorem runMoreFuel ∀ (program: List Nat) (extra fuel: Nat) (machine: Machine) (output: List Nat)
    (finished: Emit.toList (() => machine.run program fuel) = (output, Finished)):
    Emit.toList (() => machine.run program (fuel + extra)) = (output, Finished) :=
  match fuel with
    | Zero => Void.impossible (outOfFuelNotFinished (Eq.cong Pair.snd finished))
    | Succ fuel =>
      match moved: machine.step program with
        | Halt => finished
        | Fault => Void.impossible (faultedNotFinished (Eq.cong Pair.snd finished))
        | Next after None => runMoreFuel program extra fuel after output finished
        | Next after (Some value) =>
          match emitSplit value (() => after.run program fuel) output finished with
            | Witness later (Both same inner) =>
              rewrite same then
                emitJoin value
                  (() => after.run program (fuel + extra))
                  later
                  (runMoreFuel program extra fuel after later inner)
