-- A `match` on a method of another `match` that waits for a literal's type:
-- the call's own abilities, none, are settled before the outer `match` is
-- made (SW-8702, found by the fuzzer).
import Std (Fail, List, Map, Nat, Option)

def onMap (a: Nat): Nat :=
  match (match Some 1 with
    | Some m => [a]
    | None => []).map
    (n => a) with
    | [x, .._] => x
    | [] => 0

def inTuple (a: Nat): Nat :=
  match (
    (match Some (Map.fromList [(1, a)]) with
      | Some m => [m.getOr 1 0]
      | None => []).map
      (n => n + 1),
    4
  ) with
    | (x, y) => x.sum + y

def besideFailure (a: Nat): {Fail} Nat :=
  match why: (
    (match Some (Map.fromList [(1, a)]) with
      | Some m => [m.getOr 1 0]
      | None => []).map
      (n => n + 1),
    (Fail.ensure (4 > 0) "no"; 4)
  ) with
    | (x, y) => x.sum + y

theorem onMapExample: onMap 3 = 3 := byComputing

theorem inTupleExample: inTuple 3 = 8 := byComputing
