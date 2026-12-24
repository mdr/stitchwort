-- expect-error: E-UNSOLVED
-- A `match` already written with its arms first, which still waits for the
-- type it matches: `found` is from before the pipe, so a later line could
-- say its type too, and under an ability row the `match` waits for that. The
-- error has no note sending the reader to the form already written (SW-7694).
namespace Probe
import Std (Fail, Nat, Option, Text)

def read [a: Type] (text: Text): Option a := None

def size (text: Text): {Fail} Nat :=
  let found := read text
  found
    |> match
      | Some n => Succ n
      | None => Fail.fail "nothing"
