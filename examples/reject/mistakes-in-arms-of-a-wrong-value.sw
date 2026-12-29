-- expect-error: E-UNKNOWN-FIELD
-- A `match` on a wrong value: the mistakes in its arms are told too, each arm checked by itself (SW-8950). Where a type is written for the value, they are those of a `match` on any value of it.
import Std (Fail, List, Nat, Text)

ability Ask where
  ask: () → {Ask} Nat

-- The `let` says nothing of `size`'s type, nor then of `k`'s.
def belowALet (n: Nat): Nat :=
  let size := n.nope
  match size with
    | 0 => n + "a"
    | k => n + "b" + k.half

def direct (n: Nat): Nat := match n.nope with
  | Some x => x + n
  | None => n + "c"

-- `few` is a `Nat`, so it has no `nope`.
def typeWritten (xs: List Nat): Nat := match (xs.take "a": List Nat) with
  | [] => 0
  | [few, ..rest] => few.nope

def twoValues (n m: Nat): Nat := match n.nope, m with
  | 0, 0 => n + "d"
  | _, k => m + "e"

def performing (n: Nat): {Ask} Nat := match Ask.ask () + "f" with
  | 0 => Ask.ask () + "g"
  | _ => n + "h"
