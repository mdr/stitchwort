-- Chapter 7: fuel, and when to use it.
import Std (Nat, Option)

-- begin newton
-- Newton's method for the integer square root: while `guess * guess > n`,
-- the next guess is smaller, so the guess itself is the measure.
def isqrtFrom (n guess: Nat): Nat
    decreasing guess
:=
  let next := (guess + n / guess) / 2
  if next < guess then isqrtFrom n next else guess

def isqrt (n: Nat): Nat := if n ≤ 1 then n else isqrtFrom n n

test "newton" := isqrt 0 == 0 ∧ isqrt 99 == 9 ∧ isqrt 100 == 10 ∧ isqrt 1000000 == 1000
-- end newton

-- begin machine
-- A machine with no known reason to stop (Collatz). Running out of fuel is a
-- result the caller has to handle, not a made-up answer.
def collatzWithin (fuel n: Nat): Option Nat := match fuel with
  | Zero => None
  | Succ fuel => if n ≤ 1 then Some 0 else (collatzWithin fuel (if n % 2 == 0 then n / 2 else 3 * n + 1)).map (+ 1)

test "a machine with fuel" := collatzWithin 100 6 == Some 8 ∧ collatzWithin 5 6 == None
-- end machine
