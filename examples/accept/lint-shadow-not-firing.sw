-- None of these hides a local of the same definition: `_`, which binds
-- nothing, the same name in each alternative of an or-pattern, siblings that
-- each bind a name once, a name that is a top-level definition (that is
-- `W-LAMBDA-SHADOW`'s), a constructor in a pattern, a later binder after the
-- first one's scope has ended, and a declaration that allows the lint.
import Std (List, Nat, Option)

def count (xs: List Nat): Nat := xs.length

def underscores (xs: List Nat): List Nat := xs.map (_ => 1) |> .map (_ => 2)

def alternatives (o: Option (Nat, Nat)): Nat := match o with
  | Some (n, 0) | Some (0, n) => n
  | _ => 0

def siblings (xs: List Nat): List Nat := xs.map (x => x + 1) ++ xs.map (x => x * 2)

def toplevel (xs: List Nat): List Nat := xs.map (count => count + 1)

def constructors (o: Option Nat): Nat := match o with
  | Some n => n
  | None => 0

def after (n: Nat): Nat :=
  let a := n + 1
  a * [1, 2].length

def twoArms (o p: Option Nat): Nat := match o with
  | Some x => x
  | None =>
    match p with
      | Some x => x
      | None => 0

@[allow "shadow"]
def allowed (n: Nat): List Nat := [1, 2].map (n => n + 1)
