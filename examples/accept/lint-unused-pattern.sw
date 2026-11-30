-- expect-warning: L-UNUSED-PATTERN
-- A name a pattern binds and nothing uses (the lint `unused-pattern`, a
-- hint): a lambda's tuple pattern, a match arm, a `let` pattern, a record
-- pattern, a clause lambda, a comprehension variable and a function's own
-- arm. The fix writes `_` where the name is (convertible: a tuple pattern
-- with a `_` in it compiles to a smaller term); a record's field written
-- by its name alone becomes `name = _`.
import Std (List, Nat, Option, Pair)

type Person = { name: Nat, age: Nat }

def firsts (pairs: List (Pair Nat Nat)): List Nat := pairs.map (((a, b)) => a)

def arm (o: Option Nat): Nat := match o with
  | Some x => 0
  | None => 1

def bound (p: Pair Nat Nat): Nat :=
  let (a, b) := p
  a

def age (p: Person): Nat := match p with | { name, age } => age

def named (p: Person): Nat := match p with | { name = n, age } => age

def clause (xs: List (Option Nat)): List Nat := xs.filterMap (match some | Some n => 1)

def comprehension (pairs: List (Pair Nat Nat)): List Nat := [for (a, b) in pairs => b]

def clauses: Option Nat -> Pair Nat Nat -> Nat
  | Some n, (a, b) => 1
  | None, _ => 0
