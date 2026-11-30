namespace Probe.Guide

import Probe.Emit (Emit)

ability Log where
  say: Nat → {Log} ()

def collectLog (prog: () → {Log | e} a): {e} (a, List Nat) :=
  let run: List Nat → {e} (a, List Nat) :=
    handle prog() with
      | return result => said => (result, said)
      | say message, resume => said => resume () (said ++ [message])
  run []

def talk: Nat → {Log} ()
  | Zero => ()
  | Succ m => (say m; talk m)

def count: Nat → {Emit Nat} ()
  | Zero => ()
  | Succ m => (Emit.emit m; count m)

def main40(): {IO} () := IO.print "${(collectLog (() => talk 40000)).snd.length}"
def main20(): {IO} () := IO.print "${(collectLog (() => talk 20000)).snd.length}"
def mainEmit20(): {IO} () := IO.print "${(Emit.toListAcc (() => count 20000)).snd.length}"
