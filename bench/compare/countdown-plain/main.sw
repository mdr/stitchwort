-- The plain twin of `countdown`: the same loop with the number passed as an
-- argument instead of held in `State`, so the two differ only by the ability.
-- Its Lean partner is `countdown`'s (`StateM`), which makes it a mixed pair.
import Std (Fail, IO, Nat)

def countdown (remaining steps: Nat): Nat → (Nat, Nat)
  | Zero => (remaining, steps)
  | Succ fuel => if remaining == 0 then (remaining, steps) else countdown (remaining - 1) (steps + 1) fuel

def main(): {IO, Fail} () :=
  let start := match IO.args() with
    | [] => 300000000
    | [text] => Fail.need text.toNat "expected no arguments, or a number"
    | _ => Fail.fail "expected no arguments, or a number"
  let (final, steps) := countdown start 0 (start + 1)
  IO.print "${final} ${steps}"
