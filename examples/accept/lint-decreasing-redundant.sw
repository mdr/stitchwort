-- expect-warning: L-DECREASING-REDUNDANT
-- A recursive call's `[decreasing := proof]` that `auto` proves itself: from
-- the guard in scope, or from arithmetic on the call's arguments.
import Std (Nat)

def halvings (n count: Nat): Nat
    decreasing n
:=
  let next := n / 2
  if guard: next < n then halvings next (count + 1) [decreasing := guard] else count

def digitsOnto (n: Nat) (acc: List Nat): List Nat
    decreasing n
:=
  if big: 9 < n then digitsOnto (n / 10) ([n % 10, ..acc]) [decreasing := Nat.divTenLess n big] else [n, ..acc]
