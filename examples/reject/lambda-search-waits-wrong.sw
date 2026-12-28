-- expect-error: E-ARITHMETIC
import Std (Eq, List, Nat, Option)

def next (n: Nat): Option Nat := Some (n + 1)

theorem eachStep ∀ (f: Nat → Option Nat)
    (each: ∀ (x y: Nat) => f x = Some y → y < x) (x y: Nat)
    (h: f x = Some y):
    y < x :=
  each x y h

-- `next x` is more than `x`, whichever way the lambda's type is found.
def lambdaFirst (x y: Nat) (h: next x = Some y): Nat :=
  let fact := eachStep _ (a b found => rewrite <- Option.someInjective found then arithmetic) x y h
  0
