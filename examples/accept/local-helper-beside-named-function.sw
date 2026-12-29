-- A local helper that performs, with no type written, passed beside a named
-- function to parameters that share a row: either may come first.
import Std (IO, Nat)

def say (n: Nat): {IO} Nat :=
  IO.print "say ${n}"
  n

def both (f g: Nat → {e} Nat) (n: Nat): {e} Nat := f n + g n

def helperFirst (n: Nat): {IO} Nat :=
  let next := (k => (IO.print "next ${k}"; k + 1))
  both next say n

def helperLast (n: Nat): {IO} Nat :=
  let next := (k => (IO.print "next ${k}"; k + 1))
  both say next n

def main (): {IO} () :=
  IO.print "${helperFirst 3}"
  IO.print "${helperLast 3}"
