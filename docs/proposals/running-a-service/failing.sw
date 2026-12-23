-- How a built program ends, for ../running-a-service.md. The first argument
-- picks the ending: `fail` (main fails), `deep` (a recursion the compiler turns
-- into a loop), `climb N` (a recursion N calls deep that it can't), `forever`
-- (never ends), `big` (keeps a growing list).
namespace Probe

import Std (IO, Fail, List, Nat)

--| Not a tail call: each call waits for the one below it.
def depth: (n: Nat) → Nat
  | 0 => 0
  | Succ n => 1 + depth n

--| `step` applied `n` times to 0, each call waiting for the one below it.
def climb (step: Nat → Nat): (n: Nat) → Nat
  | 0 => 0
  | Succ n => step (climb step n)

def spin (n: Nat): {Partial} Nat := spin (n + 1)

def grow (kept: List (List Nat)) (n: Nat): {IO, Partial} Nat :=
  if n % 100 == 0 then IO.print "holding ${n} lists of 100000" else ()
  grow [0 ..< 100000, ..kept] (n + 1)

def main(): {IO, Fail, Partial} () :=
  IO.print "started"
  match IO.args () with
    | ["fail"] => Fail.fail "the database is not there"
    | ["deep"] =>
      IO.print "${depth 1000000}"
      IO.print "${depth 10000000}"
      IO.print "${depth 100000000}"
    | ["climb", depthText] =>
      let step: Nat → Nat := if depthText.length > 100 then (n => n + 2) else (n => n + 1)
      IO.print "climbed ${climb step (depthText.toNat.getOrElse 0)}"
    | ["forever"] => IO.print "${spin 0}"
    | ["big"] => IO.print "${grow [] 0}"
    | _ => IO.print "nothing asked"
