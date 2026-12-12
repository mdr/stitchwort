-- None of these brackets can go: they hold a call, a lambda, an operator
-- expression or a negative numeral; they are a tuple, a named argument, a
-- method section or an operator section; they head a call (`(f) x`), take a
-- field (`(p).x`), or are a prefix operator's operand (`-(5)`); or they are
-- round a pattern, a list item, a parameter.
import Std (Int, List, Nat, Option, Pair, id)

type Point = { x: Nat, y: Nat }

def add2 (a b: Nat): Nat := a + b

def calls (n: Nat) (xs: List Nat): Nat := add2 (add2 n n) (xs.length + 1)

def lambdas (xs: List Nat): List Nat := xs.map (n => n + 1)

def operators (n: Nat): Nat := (n + 1) * (n + 2)

def negatives (i: Int): Int := (-1) + i

def prefixed (i: Int): Int := -(5) + i

def tuples (n: Nat): Pair Nat Nat := id (n, n)

def pick (count x: Nat): Nat := count + x

def named (n: Nat): Nat := pick (count := 1) n

def sections (xs: List Nat): List Nat := xs.map (+ 1)

def methods (ps: List Point): List Nat := ps.map (.x)

def heads (n: Nat): Nat := (add2) n n

def fields (p: Point): Nat := (p).x

def items (n: Nat): List Nat := [(n)]

def patterns (o: Option Nat): Nat := match o with
  | (Option.Some k) => k
  | Option.None => 0

def unit: Unit := ()

def sections2 (xs: List Nat): Nat := xs.foldLeft 0 (+)
