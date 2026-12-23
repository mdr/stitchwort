namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def note (i: Nat): {IO} Nat :=
  if i == 5000000 then IO.print "half" else ()
  step 3 i
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${((List.range 0 n).map note).foldLeft 0 step}"
  | _ => Fail.fail "usage: N"
