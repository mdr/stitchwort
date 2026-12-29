-- expect-warning: L-SHADOW
-- A lambda parameter, match binder or `let` that hides a local of the same
-- definition (a parameter, pattern variable or `let`) gives two things one
-- name: the lint `shadow` (a hint) says so, with no fix, since the new name is
-- the author's choice. Hiding a top-level name is `W-LAMBDA-SHADOW`'s.
import Std (List, Nat, Option, Map)

def grouped (xs: List Nat): Map Nat (List Nat) :=
  List.foldRight xs Map.empty (x m => List.foldRight [x] Map.empty (key m => Map.insert m key [x]))

def parameter (n: Nat): List Nat := [1, 2].map (n => n + 1)

def arm (o p: Option Nat): Nat := match o with
  | Some p => p
  | None => 0

def armRest (o: Option Nat) (rest: Nat): Nat := match o with
  | Some rest => rest
  | None => 0

def twoScrutinees (a b: Option Nat): Nat := match a, b with
  | Some b, Some a => a + b
  | _, _ => 0

def rebound (n: Nat): Nat :=
  let n := n + 1
  n * 2

def matched (xs: List Nat): Nat := match xs with
  | [] => 0
  | [x, ..rest] =>
    match rest with
      | [] => x
      | [x, .._] => x

-- The call is given `rest`, not `x`.
def otherName (x: Nat) (rest: List Nat): Nat := match rest.head with
  | Some x => x
  | None => x

-- The call is given `rows`, not `n`.
def otherCallback (n: Nat) (rows: List Nat): List Nat := rows.map (n => n + 1)

-- Only an argument after the function uses `n`.
def laterArgument (n: Nat): Nat := [1, 2].foldRight (f := x n => x + n) (initial := n)

-- A bind of something else.
def otherBind (x: Nat) (o: Option Nat): Option Nat :=
  let x <- o
  Some (x + 1)

-- A comprehension's variable, whatever its list is made of.
def comprehended (x: Nat) (rows: List Nat): List Nat := [for x in rows.take x => x + 1]
