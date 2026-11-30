namespace Probe.Bench

import Std (List)
import Probe.Emit (Emit)

def count: Nat → {Emit Nat} ()
  | Zero => ()
  | Succ m =>
    Emit.emit m
    count m

def plain: Nat → List Nat
  | Zero => []
  | Succ m => [m, ..plain m]

def n: Nat := 1000000

def mainCons(): {IO} () := IO.print "${(Emit.items (() => count n)).length}"
def mainAcc(): {IO} () := IO.print "${(Emit.toListAcc (() => count n)).snd.length}"
def mainFold(): {IO} () := IO.print "${(Emit.fold 0 (+) (() => count n)).snd}"
def mainPrint(): {IO} () := Emit.forEach (i => if i % 200000 == 0 then IO.print "${i}" else ()) (() => count n)
def mainPlain(): {IO} () := IO.print "${(plain n).length}"
