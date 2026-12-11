-- A list comprehension lowers to a lambda over its generator's variable: code
-- the reader didn't write as a lambda, so it is no composition even when the
-- item is calls nested on that variable.
import Std (List, Nat)

def inc (n: Nat): Nat := n + 1

def double (n: Nat): Nat := n * 2

def comprehension (xs: List Nat): List Nat := [for x in xs => double (inc x)]

def deeper (xs: List Nat): List Nat := [for x in xs => double (double (inc x))]

def second (xs: List Nat): List Nat := [for x in xs, y in xs => double (inc y)]
