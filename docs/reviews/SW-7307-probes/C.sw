namespace C

import Std (List, Nat, Fail, Result)

ability Choose where
  choose: () → {Choose} Bool

ability Tick where
  tick: Nat → {Tick} Nat

def allResults (prog: () → {Choose | e} a): {e} List a :=
  handle prog() with
    | return x => [x]
    | choose u, k => List.append (k True) (k False)

def ticking (start: Nat) (prog: () → {Tick | e} a): {e} Pair a Nat :=
  let run: Nat → {e} Pair a Nat :=
    handle prog() with
      | return x => st => MkPair x st
      | tick n, k => st => k (st + n) (st + n)
  run start

def pos8 (a b c d e f g h: Nat): List Nat := [a, b, c, d, e, f, g, h]

def slow (n: Nat): Nat := n + n * 2

def flip (x: Nat): {Choose} Nat := if choose() then x else x * 100

def withProof (a: Nat) (p: a = a) (b: Nat) (k: Nat → Nat): Nat := k (a * 10 + b)

-- Each argument position of one call resumed twice by the handler.
def c1: List (List Nat) := allResults (() => pos8 (flip 1) 2 (flip 3) 4 5 6 7 (slow 8))

def c2: List (List (List Nat)) := allResults (() => [1, 2].map (x => pos8 x (flip x) 3 4 5 6 7 (slow x)))

def c3: Pair (List (List Nat)) Nat :=
  ticking 0 (() => [1, 2, 3].map (x => pos8 (tick x) x (tick 10) 4 5 6 (slow x) (tick 100)))

def c4: Pair (List (List Nat)) Nat :=
  ticking 5 (() => allResults (() => pos8 (flip (tick 1)) 2 (tick 2) 4 5 6 7 (flip 8)))

def c5: List (Pair (List Nat) Nat) :=
  allResults (() => ticking 5 (() => pos8 (flip (tick 1)) 2 (tick 2) 4 5 6 7 (flip 8)))

def c6 (y: Nat): List Nat := allResults (() => withProof (flip 1) byComputing (slow 2) (z => z + y))

def c7: Result (List Nat) Text :=
  Fail.toResult (() => [1, 2, 3].map (x => withProof (slow x) byComputing (Fail.ensure (x < 3) "big"; x) (z => z + x)))

theorem t1: c1
      = [
        [1, 2, 3, 4, 5, 6, 7, 24],
        [1, 2, 300, 4, 5, 6, 7, 24],
        [100, 2, 3, 4, 5, 6, 7, 24],
        [100, 2, 300, 4, 5, 6, 7, 24]
      ] :=
  byComputing

theorem t2: c2.length = 4 := byComputing

theorem t3: c3.snd = 336 := byComputing

theorem t6: c6 7 = [23, 1013] := byComputing

def main(): {IO} () :=
  IO.print "${c1}"
  IO.print "${c2}"
  IO.print "${c3.fst} ${c3.snd}"
  IO.print "${c4.fst} ${c4.snd}"
  IO.print "${c5.map (p => p.fst)} ${c5.map (p => p.snd)}"
  IO.print "${c6 7}"
  IO.print "${c7.isOk}"
