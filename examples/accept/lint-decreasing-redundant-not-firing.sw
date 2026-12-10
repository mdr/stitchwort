-- None of these is a given `decreasing` proof `auto` finds itself: one that
-- names a lemma from a fact `auto` can't read (`Set.sizePopMin` turns the
-- `popMin` equation into the decrease), a call with no proof written, and a
-- definition that never needs one.
import Std (Nat, Set)

def drain (set: Set Nat) (total: Nat): Nat
    decreasing set.size
:=
  match found: set.popMin with
    | None => total
    | Some (least, rest) => drain rest (total + least) [decreasing := Set.sizePopMin set least rest found]

def halvings (n count: Nat): Nat
    decreasing n
:=
  let next := n / 2
  if next < n then halvings next (count + 1) else count

def plain (n: Nat): Nat := n + 1
