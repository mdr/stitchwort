-- expect-warning: L-REDUNDANT-BRACKETS
-- A pair of brackets round one piece, an argument or an operand, does
-- nothing: a name, a dotted name, a literal, a list, a record, a tuple or
-- brackets of their own. The lint `redundant-brackets` (a hint) says so, and
-- its fix drops them, the same term.
import Std (List, Nat, Option, Pair, Text)

type Point = { x: Nat, y: Nat }

def add3 (a b c: Nat): Nat := a + b + c

def names (n: Nat) (xs: List Nat): Nat := add3 (n) (xs.length) (n)

def literals (n: Nat): Nat := add3 (1) (n) (n)

def operands (n: Nat) (xs: List Nat): Nat := (n) + (xs.length) * (2)

def text (name: Text): Text := "hello " ++ (name) ++ (" there")

def bracketed (n: Nat): Nat := add3 ((n)) n n

def lists (xs: List Nat): List Nat := List.append ([1, 2]) (xs)

def records (n: Nat): Nat := Point.x ({ x = n, y = 0 })

def tuples (n: Nat): Nat := Pair.fst ((n, 2))

def annotated (n: Nat): Nat := add3 ((n: Nat)) n n

def constructors (xs: List Nat): List (Option Nat) := xs.map (Option.Some)
