-- expect-warning: L-LAMBDA-BRACKETS
-- A lambda whose parameter is a tuple pattern needs only the pattern's own
-- brackets: `(a, b) => e`, not `((a, b)) => e`. The lint `lambda-brackets` (a
-- hint) says so, and its fix drops the outer pair, the same term. A tuple of
-- three and a pattern after another parameter count too.
import Std (List, Nat, Pair)

def sums (pairs: List (Pair Nat Nat)): List Nat := pairs.map (((a, b)) => a + b)

def weighted (pairs: List (Pair Nat Nat)): Nat := pairs.foldLeft 0 (acc ((a, b)) => acc + a * b)

def triples (xs: List (Pair Nat (Pair Nat Nat))): List Nat := xs.map (((a, b, c)) => a + b + c)
