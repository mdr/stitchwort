-- expect-warning: L-RANGE
-- A written `List.range a b` is the range `a ..< b`, and `List.range a (b + 1)`
-- is `a ..= b`: the lint `range` (a hint) says so, and its fix writes it, as
-- the same term. An operand that binds more loosely than a range, or a range
-- that is an operand of `++` or arithmetic, gets brackets.
import Std (List, Nat, Bool, Text)

def below (n: Nat): List Nat := List.range 0 n

def through (n: Nat): List Nat := List.range 1 (n + 1)

def sized (xs: List Text): List Nat := List.range 0 xs.length

def shifted (a b: Nat): List Nat := List.range (a + 1) (b * 2)

def chosen (c: Bool) (n: Nat): List Nat := List.range (if c then 1 else 2) n

def joined (n: Nat): List Nat := List.range 0 n ++ List.range n (n + 3)

def mapped (n: Nat): List Nat := List.range 0 n |> .map (i => i + 1)

def counted (n: Nat): Nat := (List.range 0 n).length

def spread (n: Nat): List Nat := [0, ..List.range 1 n]

def fixed: List Nat := List.range 0 4
