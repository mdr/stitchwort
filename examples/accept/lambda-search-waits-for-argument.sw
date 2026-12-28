-- metrics: retry last_check: rescued
-- The proof searches in the lambdas need `f`, which only an argument after them
-- says. Nothing is expected of the value of a `let`, so the lambda has to wait
-- for the arguments. (SW-3437)
import Std (Eq, List, Nat, Option)

def next (n: Nat): Option Nat := Some (n + 1)

theorem eachStep ∀ (f: Nat → Option Nat)
    (each: ∀ (x y: Nat) => f x = Some y → x < y) (xs: List Nat)
    (ran: List.map xs f = List.map xs next) (x y: Nat)
    (h: f x = Some y):
    x < y :=
  each x y h

def lambdaFirst (xs: List Nat) (x y: Nat) (h: next x = Some y): Nat :=
  let fact := eachStep _ (a b found => rewrite <- Option.someInjective found then arithmetic) xs byComputing x y h
  0

-- The second lambda is met only once the first has waited.
def twoLambdas (xs: List Nat) (x y: Nat) (h: next x = Some y): Nat :=
  let one := eachStep _ (a b found => rewrite <- Option.someInjective found then arithmetic) xs byComputing x y h
  let two := eachStep _ (a b found => rewrite <- Option.someInjective found then arithmetic) xs byComputing x y h
  0

def typedParameters (xs: List Nat) (x y: Nat) (h: next x = Some y): Nat :=
  let fact :=
    eachStep _ ((a b: Nat) found => rewrite <- Option.someInjective found then arithmetic) xs byComputing x y h
  0
