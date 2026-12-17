-- expect-warning: L-GUARD-REPEAT
-- A guard that begins by comparing two names the arm's patterns bind says
-- what a name written twice in the pattern says (the lint `guard-repeat`, a
-- hint): `| (a, b) if a = b` is `| (a, a)`. It covers a `match` arm, a
-- definition's arm and a clause lambda's; the fix writes the first name for
-- the second and leaves the comparison out of the guard (the same term).
import Std (List, Nat, Option, Pair)

def whole (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a = b => a
  | _ => 0

def rest (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a = b && a > 2 => a
  | _ => 0

def clauses: Pair Nat Nat -> Nat
  | (a, b) if a = b ∧ a < 5 => 1
  | _ => 0

def lambdas (ps: List (Pair Nat Nat)): List Nat := ps.filterMap (match some | (a, b) if a = b => 1)

def spread: Nat -> Option Nat -> Nat
  | n, Some m if n = m => n
  | _, _ => 0

-- A `b` the rest of the guard or the body still uses is written `a` there by
-- the fix; a guard written `b = a` is the same turned round. Both fixes are
-- the same function, not the same term (class proved equal).
def usedInBody (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a = b => a + b
  | _ => 0

def usedInGuard (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a = b && b > 1 => a
  | _ => 0

def usedUnderOtherBinder (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a = b => ((c: Nat) => c + b) a
  | _ => 0

def reversed (p: Pair Nat Nat): Nat := match p with
  | (a, b) if b = a => a
  | _ => 0

def reversedUsed (p: Pair Nat Nat): Nat := match p with
  | (a, b) if b = a && b > 1 => a + b
  | _ => 0

-- A body that tests two of the arm's names with `==` gets the hint too, with
-- no fix: an arm `| (a, a) => 1` before this one says it, but as the type's
-- `=`, not a `Bool` test, so the term would change.
def bodyTest (p: Pair Nat Nat): Nat := match p with | (a, b) => if a == b then a else b + 1
