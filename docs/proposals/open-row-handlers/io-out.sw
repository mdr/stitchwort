namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Result)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
type Step =
  | Done (state: Nat)
  | Out (message: Text) (i: Nat) (rest: Nat) (state: Nat)
def noisy (i acc: Nat): Nat → Step
  | Zero => Done acc
  | Succ rest =>
    let next := step acc i
    if i == 5000000 then Out "half" (i + 1) rest next else noisy (i + 1) next rest
def drive (i acc rest: Nat): {IO, Partial} Nat := match noisy i acc rest with
  | Done total => total
  | Out message j left state =>
    IO.print message
    drive j state left
def main(): {IO, Fail, Partial} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${drive 0 0 n}"
  | _ => Fail.fail "usage: N"
