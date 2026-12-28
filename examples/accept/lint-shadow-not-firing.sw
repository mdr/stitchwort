-- None of these hides a local of the same definition: `_`, which binds
-- nothing, the same name in each alternative of an or-pattern, siblings that
-- each bind a name once, a name that is a top-level definition (that is
-- `W-LAMBDA-SHADOW`'s), a constructor in a pattern, a later binder after the
-- first one's scope has ended, and a declaration that allows the lint, and a `match` arm that
-- rebinds the name of the variable it matches (also as the receiver of a
-- dot call, and per scrutinee).
import Std (Bool, Char, List, Nat, Option, Set)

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

def predecessor (k: Nat): Nat := match k with
  | Succ k => k
  | 0 => 0

def tail (xs: List Nat): Nat := match xs with
  | [x, ..xs] => x + xs.length
  | [] => 0

def paren (c: Char): Bool := match c with
  | c if c == '(' => True
  | _ => False

def seenNew (seen: Set Nat) (x: Nat): Nat := match seen.insertNew x with
  | Some seen => seen.size
  | None => 0

def pairs (a b: Option Nat): Nat := match a, b with
  | Some a, Some b => a + b
  | _, _ => 0

@[allow "shadow"]
def allowed (n: Nat): List Nat := [1, 2].map (n => n + 1)

-- What the matched call leaves of a variable it is given takes its name.
def next (count: Nat) (rest: List Nat): Option (Nat, List Nat) := match rest with
  | [x, ..rest] => Some (x + count, rest)
  | [] => None

def firstTwo (rest: List Nat): Nat := match next 0 rest with
  | Some (x, rest) => x + rest.length
  | None => 0
