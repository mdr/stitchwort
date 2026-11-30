-- None of these has an unused pattern variable to report: a name starting
-- with `_`, `_` itself, a name used in the body, a guard, a nested lambda,
-- or a dot call, a constructor named alone, a plain
-- parameter (unused parameters are not this lint's), a variable of an
-- or-pattern (every alternative would have to change), and a declaration
-- that allows the lint.
import Std (Bool, List, Nat, Option, Pair)

type Person = { name: Nat, age: Nat }

def underscore (o: Option Nat): Nat := match o with
  | Some _x => 0
  | None => 1

def wildcard (pairs: List (Pair Nat Nat)): List Nat := pairs.map (((_, b)) => b)

def used (o: Option Nat): Nat := match o with
  | Some x => x + 1
  | None => 1

def guarded (o: Option Nat): Nat := match o with
  | Some x if x > 2 => 1
  | _ => 0

def nested (o: Option Nat): List Nat := match o with
  | Some x => [1, 2].map (y => y + x)
  | None => []

def dotted (pairs: List (Pair Nat Nat)): List Nat := pairs.map (p => p.fst + p.snd)

def tupleDotted (xs: List (Pair (List Nat) Nat)): List Nat := xs.map (((ys, n)) => ys.length + n)

def punned (p: Person): Nat := match p with | { name, age } => name + age

def parameter (n unused: Nat): Nat := n

def either: Option Nat -> Nat
  | Some 1 | Some 2 => 0
  | Some _ => 1
  | None => 2

def oneArm (b: Bool): Nat := match b with
  | True => 1
  | False => 0

@[allow "unused-pattern"]
def allowed (o: Option Nat): Nat := match o with
  | Some x => 0
  | None => 1
