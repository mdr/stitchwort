namespace Probe
import Std (Empty, Fail, IO, List, Nat, State, Result)
def modulus: Nat := 1000000007
def step (acc i: Nat): Nat := (acc + i * i % 7) % modulus
ability Both where
  modify: (Nat → Nat) → {Both} ()
  flip: () → {Both} ()
def execBoth (init: Nat) (prog: () → {Both} ()): Nat :=
  let go: (Nat, Bool) → Nat :=
    handle prog() with
      | return x => st => st.fst
      | Both.modify f, k => st => k () (f st.fst, st.snd)
      | Both.flip u, k => st => k () (st.fst, not st.snd)
  go (init, True)
def both (i: Nat): Nat → {Both} ()
  | Zero => ()
  | Succ rest =>
    Both.modify (acc => step acc i)
    Both.flip ()
    both (i + 1) rest
def go (n: Nat): Nat := execBoth 0 (() => both 0 n)
def main(): {IO, Fail} () := match IO.args() with
  | [text] => IO.print "${go (Fail.need text.toNat "n")}"
  | _ => Fail.fail "usage: N"
