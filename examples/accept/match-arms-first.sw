-- The value first and the arms after it, `e |> match`, where only the arms
-- say what type the value has (SW-7694): `match e with` waits for the type
-- before it reads them (`examples/reject/match-arms-would-say-type.sw`).
namespace Probe
import Std (Nat, Option, Text)

def read [a: Type] (text: Text): Option a := None

def size (text: Text): Nat :=
  read text
    |> match
      | Some n => Succ n
      | None => 0

test "nothing read" := size "seven" == 0
