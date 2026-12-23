namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
def loop (i: Nat) (acc: List Text): Nat → List Text
  | Zero => acc
  | Succ rest => loop (i + 1) ["${i}", ..acc] rest
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print (loop 0 [] n |> Text.concat)
  | _ => Fail.fail "usage: N"
