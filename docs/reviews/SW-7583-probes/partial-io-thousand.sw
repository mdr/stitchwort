namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def loop (i n acc: Nat): {IO, Partial} Nat :=
  if i == n then acc
  else
    let next := step acc i
    if i % 1000 == 0 then IO.print "x" else ()
    loop (i + 1) n next
def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${loop 0 n 0}"
  | _ => Fail.fail "usage: N"
