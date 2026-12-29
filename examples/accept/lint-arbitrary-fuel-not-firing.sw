-- Fuel the lint `arbitrary-fuel` leaves alone.
import Std (Nat, Option, Fail, IO)

-- Running out is an answer the caller handles.
def findFrom: (fuel: Nat) → (n: Nat) → Option Nat
  | Zero, _ => None
  | Succ fuel, n => if n == 0 then Some 0 else findFrom fuel (n / 2)

def found (n: Nat): Option Nat := findFrom 64 n

-- Running out fails.
def failFrom: (fuel: Nat) → (n: Nat) → {Fail} Nat
  | Zero, _ => Fail.fail "out of fuel"
  | Succ fuel, n => if n == 0 then 0 else failFrom fuel (n / 2)

def failed (n: Nat): {Fail} Nat := failFrom 64 n

-- The fuel is computed from the input at the call.
def countFrom: (fuel: Nat) → (n: Nat) → Nat
  | Zero, _ => 0
  | Succ fuel, n => if n == 0 then 0 else Succ (countFrom fuel (n / 2))

def counted (n: Nat): Nat := countFrom n n

-- One call with a computed fuel is enough.
def mixed: (fuel: Nat) → (n: Nat) → Nat
  | Zero, _ => 0
  | Succ fuel, n => if n == 0 then 0 else Succ (mixed fuel (n / 2))

def mixedLiteral (n: Nat): Nat := mixed 64 n
def mixedComputed (n: Nat): Nat := mixed (n + 1) n

-- Only a test calls it: tests don't count.
def onlyTested: (fuel: Nat) → (n: Nat) → Nat
  | Zero, _ => 0
  | Succ fuel, n => if n == 0 then 0 else Succ (onlyTested fuel (n / 2))

test "only tested" := onlyTested (fuel := 64) (n := 5) == 3

-- The measure is the value: no fuel.
def halvingsMeasured (n: Nat): Nat
    decreasing n
:=
  if big: 0 < n then Succ (halvingsMeasured (n / 2)) else 0

-- The parameter is not only counted down: it is used.
def usesFuel: (fuel: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ fuel, n => usesFuel fuel (n + fuel)

def callsUsesFuel (n: Nat): Nat := usesFuel 8 n

-- Passed on as a value: its callers can't be read.
def passedOn: (fuel: Nat) → (n: Nat) → Nat
  | Zero, _ => 0
  | Succ fuel, n => if n == 0 then 0 else Succ (passedOn fuel (n / 2))

def applyTo (f: Nat → Nat → Nat) (n: Nat): Nat := f 3 n

def viaValue (n: Nat): Nat := passedOn 64 n + applyTo passedOn n

-- Nothing stops the recursion early: the number is how many times the work is
-- done, not a cap on a search.
def power: (times: Nat) → (x: Nat) → Nat
  | Zero, _ => 1
  | Succ times, x => x * power times x

def cube (x: Nat): Nat := power 3 x

-- Running out performs an action, `IO`'s own or a definition's that has the
-- ability: the last turn closes the shop, and the number is how many
-- customers the caller asked for.
def serve: (customers: Nat) → (n: Nat) → {IO} ()
  | Zero, _ => IO.print "closed"
  | Succ customers, n => if n == 0 then () else serve customers (n / 2)

def close (n: Nat): {IO} () := IO.print "closed at ${n}"

def serveTill: (customers: Nat) → (n: Nat) → {IO} ()
  | Zero, n => close n
  | Succ customers, n => if n == 0 then () else serveTill customers (n / 2)

def servesThree (n: Nat): {IO} () :=
  serve 3 n
  serveTill 3 n
