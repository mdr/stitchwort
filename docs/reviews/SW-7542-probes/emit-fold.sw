namespace Probe

import Std (Emit, Fail, IO, Nat)

def emitting (i: Nat): Nat → {Emit Nat} ()
  | Zero => ()
  | Succ rest =>
    Emit.emit (i * i % 7)
    emitting (i + 1) rest

def go (n: Nat): Nat := (Emit.fold 0 (acc x => (acc + x) % 1000000007) (() => emitting 0 n)).fst

def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
