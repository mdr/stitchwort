-- What the wrapping costs a request. `main` answers `requests` requests with
-- `layers` handlers around a small service function (0, 3 or 5), and prints
-- the total of the prices. The paper's figures are this file built with
-- `stitchwort build --native --optimize`, the two numbers in `main` varied,
-- counted with `/usr/bin/time -l`.
namespace Wrapping

import Std (Empty, Fail, IO, List, Nat)

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

ability Caller where
  who: () → {Caller} Nat

ability Log where
  write: (Nat, List (Nat, Nat)) → {Log} ()

def price (grams: Nat): Nat := 250 + 4 * (grams / 100)

--| The service function with no abilities, for the base line.
def bare (grams: Nat): Nat := if grams > 30000 then 422 else price grams

--| The service function: one question to `Caller`, one log line, and a
--| `Throw` it doesn't take here.
def quote (grams: Nat): {Caller, Log, Throw Nat} Nat :=
  if grams > 30000 then throw 422
  else
    let pence := price grams
    Log.write (1, [(0, Caller.who ()), (1, pence)])
    pence

def asCaller (user: Nat) (prog: () → {Caller | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Caller.who _, resume => resume user

def errorsToAnswers (prog: () → {Throw Nat | e} Nat): {e} Nat :=
  handle prog() with
    | return result => result
    | Throw.raise error, _ => error

def withFields (extra: List (Nat, Nat)) (prog: () → {Log | e} a): {Log | e} a :=
  handle prog() with
    | return result => result
    | Log.write entry, resume =>
      Log.write (entry.fst, extra ++ entry.snd)
      resume ()

--| The level is off: every line is dropped.
def logOff (prog: () → {Log | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Log.write _, resume => resume ()

def three (grams: Nat): Nat := logOff (() => errorsToAnswers (() => asCaller 7 (() => quote grams)))

def five (id grams: Nat): Nat := logOff (() =>
  withFields [(9, id)] (() => Fail.recover (_ => 500) (() => errorsToAnswers (() => asCaller 7 (() => quote grams)))))

def total (layers: Nat): Nat → Nat → Nat
  | 0, sum => sum
  | Succ n, sum =>
    let answer :=
      if layers == 0 then bare (n % 4000)
      else if layers == 3 then three (n % 4000)
      else five n (n % 4000)
    total layers n (sum + answer)

def main(): {IO} () :=
  let requests := 1000000
  let layers := 5
  IO.print "${total layers requests 0}"
