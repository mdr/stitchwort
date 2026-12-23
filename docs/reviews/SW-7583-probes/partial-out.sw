namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
type Out = { i: Nat, acc: Nat }
def quiet (i n acc every: Nat): {Partial} Out :=
  if i == n then ({ i, acc }: Out)
  else
    let next := step acc i
    if i % every == 0 then ({ i, acc = next }: Out) else quiet (i + 1) n next every
def loop (i n acc: Nat): {IO, Partial} Nat :=
  let out := quiet i n acc 1000
  if out.i == n then out.acc
  else
    IO.print "x"
    loop (out.i + 1) n out.acc
def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${loop 0 n 0}"
  | _ => Fail.fail "usage: N"
