namespace Probe
import Std (Array, Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
type Held = { cells: Array Nat, size: Nat }
def loop (held: Held) (i: Nat): Nat → Held
  | Zero => held
  | Succ rest =>
    let { cells, size } := held
    let same: Held := { cells, size }
    if i == 5000000 then same else loop { cells = cells.set (i % 1000) i, size = size + 1 } (i + 1) rest
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    let last := loop { cells = Array.replicate 1000 0, size = 0 } 0 n
    IO.print "${last.size} ${last.cells.getOr 5 0}"
  | _ => Fail.fail "usage: N"
