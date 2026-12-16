-- expect-error: E-ABILITY
-- A `let` read as the receiver of a method that performs, in a function
-- that can't: the binding's type is a plain record, but the effects
-- pre-pass must not reuse what it found for the rest before the binding,
-- since there `c.take` found no method at all
-- (docs/proposals/effects-memo-across-lets.md).
import Std (Fail, Nat)

def next (k: Nat): {Fail} Nat := match k with
  | Zero => Fail.fail "zero"
  | Succ m => m

type Counter = | MkCounter (n: Nat)

def Counter.take (c: Counter): {Fail} Nat := next c.n

def receiver (m: Nat): Nat :=
  let c := MkCounter m
  let start := m + 1
  c.take + start
