-- expect-warning: L-ARBITRARY-FUEL
-- A parameter the function only counts down (`Zero` and `Succ fuel`, passing
-- `fuel` on to itself) is a fuel. When every call gives it a number written in
-- the program, and running out returns an ordinary answer, the number is a
-- guess and the answer for a bigger input is silently wrong: the lint
-- `arbitrary-fuel` (a hint) says so. Use `decreasing` with a measure, compute
-- the fuel from the input, or make running out a failure or `None`. Where the
-- fuel is proved enough, `@[allow "arbitrary-fuel"] -- why` silences it.
import Std (Nat, IO)

def steps: Nat := 1000

-- Fires: a literal fuel, and running out gives `0`.
def halvings: (fuel: Nat) → (n: Nat) → Nat
  | Zero, _ => 0
  | Succ fuel, n => if n == 0 then 0 else Succ (halvings fuel (n / 2))

def bits (n: Nat): Nat := halvings 64 n

-- Fires: a constant whose body is a number is as good as a literal, and the
-- fuel is matched in the body.
def countDown (fuel n: Nat): Nat := match fuel with
  | Zero => n
  | Succ rest => if n == 0 then 0 else countDown rest (n - 1)

def slow (n: Nat): Nat := countDown steps n

-- Not: the proved fuel is allowed.
@[allow "arbitrary-fuel"] -- 16 halvings cover every `n` below 2^16, which the caller checks
def halvingsSmall: (fuel: Nat) → (n: Nat) → Nat
  | Zero, _ => 0
  | Succ fuel, n => if n == 0 then 0 else Succ (halvingsSmall fuel (n / 2))

def smallBits (n: Nat): Nat := halvingsSmall 16 n

-- Fires: the function prints as it goes, but running out only gives `0`.
def printed: (fuel: Nat) → (n: Nat) → {IO} Nat
  | Zero, _ => 0
  | Succ fuel, n =>
    if n == 0 then 0
    else
      IO.print "${n}"
      printed fuel (n / 2)

def printsAll (n: Nat): {IO} Nat := printed 64 n
