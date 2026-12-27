-- `read holds` finds `read`'s `make` from the type of `holds`. The refusals of
-- the two lists are compared before `make` is known, and there `refusal (make
-- x 0)` waits for `make` several calls down: `findMap` tests the first column's
-- answer, a `map` of a `match` on `make x 0`'s number. The new row's number is
-- 0, which is never refused, so the other side is one column on already. The
-- two are compared again, whole, once `make` is found.
import Std (List, Nat, Option, Text)

type Row = { id: Nat, order: Nat, count: Nat }

type Saved = { refused: Option Text, make: Nat → Row }

--| Why a number is refused.
def tooLarge (n: Nat): Option Nat := if n ≤ 100 then None else Some n

--| The first column whose number is refused.
def refusal (row: Row): Option Text := [("id", Row.id), ("order", Row.order), ("count", Row.count)].findMap (column =>
  (tooLarge (column.snd row)).map (_ => column.fst))

def saving (make: Nat → Row): Saved := { refused = refusal (make 0), make }

def rowOf (order count id: Nat): Row := { id, order, count }

def Holds: (saved: List Saved) → Prop
  | [] => Unit
  | [one, ..rest] => one.refused = None ∧ Holds rest

theorem read ∀ [make: Nat → Nat → Row] [xs: List Nat] (holds: Holds (xs.map (x => saving (make x)))): 0 = 0 :=
  byComputing

theorem used ∀ (order: Nat) (counts: List Nat)
    (holds: Holds (counts.map (count => saving (rowOf order count)))):
    0 = 0 :=
  read holds
