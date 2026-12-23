namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Text)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
ability Log where
  say: Text → {Log} ()
def loop (i acc: Nat): Nat → {Log, IO} Nat
  | Zero => acc
  | Succ rest =>
    if i == 5000000 then Log.say "half" else ()
    loop (i + 1) (step acc i) rest
def loud (prog: () → {Log, IO} Nat): {IO} Nat :=
  handle prog() with
    | return x => x
    | Log.say t, k => (IO.print t; k ())
def main(): {IO, Fail} () := match IO.args() with
  | [text] =>
    let n := Fail.need text.toNat "n"
    IO.print "${loud (() => loop 0 0 n)}"
  | _ => Fail.fail "usage: N"
