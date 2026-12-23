namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def note (i: Nat): {IO} () := if step 3 i == 5000000 then IO.print "half" else ()
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    (List.range 0 n).forEach note
  | _ => Fail.fail "usage: N"
