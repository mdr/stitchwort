-- In a definition that performs an ability, a `match` whose scrutinee
-- performs nothing once its callbacks are known to be pure (`xs.find p`,
-- with `List.find` effect-polymorphic) names an equation about the
-- scrutinee as written, as in a pure definition, so it can fill a proof
-- field (SW-6871). A scrutinee that does perform is run first, and its
-- equation is about the result; the pure one beside it is still as written.
-- A local definition nested in another, used in such a scrutinee, is
-- admitted early for the `match`'s motive (`nestedCount` failed with
-- `E-LOCAL-DEFINITION` before, pure or not).
import Std (Fail, List, Option)

ability Ask where
  ask: () → {Ask} Nat

type Clean = { xs: List Nat, none: xs.find (x => x == 3) = None }

def pureClean (xs: List Nat): Option Clean := match found: xs.find (x => x == 3) with
  | Some _ => None
  | None => Some { xs, none = found }

def failClean (xs: List Nat): {Fail} Clean := match found: xs.find (x => x == 3) with
  | Some _ => Fail.fail "a 3 is in the list"
  | None => { xs, none = found }

def askClean (xs: List Nat): {Ask} Option Clean := match asked: Ask.ask(), found: xs.find (x => x == 3) with
  | 0, _ => None
  | _, Some _ => None
  | _, None => Some { xs, none = found }

-- The test as a local definition inside another: the `match`'s motive
-- mentions it, so it is admitted before the one it is in.
def nestedClean (lists: List (List Nat)): {Fail} List Clean :=
  def clean (xs: List Nat): {Fail} Clean :=
    def isThree (x: Nat): Bool := x == 3
    match found: xs.find isThree with
      | Some _ => Fail.fail "a 3 is in the list"
      | None => { xs, none = found }
  lists.map clean

def nestedCount (xs: List Nat): Nat :=
  def count (ys: List Nat): Nat :=
    def isThree (x: Nat): Bool := x == 3
    match ys.find isThree with
      | Some _ => 1
      | None => 0
  count xs

test "failClean" := Fail.toOption (() => failClean [1, 2]) |> .map .xs == Some [1, 2]

test "nestedClean" := Fail.toOption (() => nestedClean [[1], [2, 3]]) |> .isNone

test "nestedCount" := nestedCount [1, 3] == 1
