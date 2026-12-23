-- The effect-handlers benchmark suite's countdown: a `State` holds a number,
-- and a loop reads it and puts back one less until it reads zero. All the work
-- is the two operations. Prints the final state and the number of steps. The
-- argument is the starting number (default 300000000).
--
-- The state decides when the loop stops, which the compiler can't see, so the
-- loop also counts down `fuel`, enough to reach the zero (docs/guide/07); the
-- Lean program carries the same.
import Std (Fail, IO, Nat, State)

def countdown (steps: Nat): Nat → {State Nat} Nat
  | Zero => steps
  | Succ fuel =>
    let remaining := State.get ()
    if remaining == 0 then steps
    else
      State.put (remaining - 1)
      countdown (steps + 1) fuel

def main(): {IO, Fail} () :=
  let start := match IO.args() with
    | [] => 300000000
    | [text] => Fail.need text.toNat "expected no arguments, or a number"
    | _ => Fail.fail "expected no arguments, or a number"
  let (final, steps) := State.run start (() => countdown 0 (start + 1))
  IO.print "${final} ${steps}"
