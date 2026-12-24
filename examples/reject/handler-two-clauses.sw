-- expect-error: E-DUPLICATE
-- One clause handles an operation, whatever its argument: two that take the
-- argument apart are a `match` inside one.
import Std (Nat)

ability Ask where
  ask: Nat → {Ask} Nat

def answer (x: Nat): Nat :=
  handle Ask.ask x with
    | return n => n
    | ask 0, k => k 1
    | ask (Succ n), k => k n
