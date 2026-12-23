-- An ability declared after an abstract type in its namespace: the result
-- types its declaration generates compute, so its operations have the types
-- written (SW-7679).
namespace Sealed
import Std (Nat)

abstract type Hidden = { n: Nat }

ability Ask where
  ask: () -> {Ask} Nat

def Hidden.make (n: Nat): Hidden := { n = n }

def Hidden.get (hidden: Hidden): Nat := hidden.n

def asked: () -> {Ask} Hidden
  | () => Hidden.make (ask ())

def answer (n: Nat) (question: () -> {Ask} Hidden): Hidden :=
  handle question () with
    | return hidden => hidden
    | ask (), resume => resume n

test "the handler answers" := (answer 3 asked).get == 3
