-- expect-error: E-UNSOLVED
-- A `match` already written with its arms first, which still waits for the
-- type it matches (under an ability row, as here): the error has no note
-- sending the reader to that form (SW-7694).
namespace Probe
import Std (Fail, Nat, Option, Text)

def read [a: Type] (text: Text): Option a := None

def size (text: Text): {Fail} Nat := read text |> match
  | Some n => Succ n
  | None => Fail.fail "nothing"
