namespace Probe

import Std (List, Nat)

ability Counter where
  bump: Nat → {Counter} Nat

def deep (fuel: Nat): {Counter} Nat := match fuel with
  | Zero => 0
  | Succ more =>
    let seen := Counter.bump 1
    1 + deep more

def plain (fuel: Nat): Nat := match fuel with
  | Zero => 0
  | Succ more => 1 + (plain more) * 1

def runCounter (program: () → {Counter} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Counter.bump by, k => state => k state (state + by)
  go 0

def main(): {IO} () :=
  let answer := runCounter (() => deep 20000000)
  IO.print "${answer}"
