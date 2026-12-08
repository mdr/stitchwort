-- expect-error: E-REWRITE-NOTHING
-- `match r: first xs` replaced `first xs` with `None` in `found`, so the
-- generated equation `classify.eq.none`, whose left side `classify xs`
-- computes to a `match` on `first xs`, finds nothing in it: the error says
-- `found` was already refined.
import Std (Nat, Option, Void, List)

def first (xs: List Nat): Option Nat := match xs with
  | [] => None
  | [x, ..rest] => Some x

def classify (xs: List Nat): Option Nat := match r: first xs with
  | None => None
  | Some n => Some (n + 1)

theorem classifyNone ∀ (xs: List Nat) (found: classify xs = Some 3): True := match r: first xs with
  | None => Void.impossible (rewrite classify.eq.none xs r at found then Option.noneNotSome 3 found)
  | Some n => byComputing
