-- expect-warning: L-BOOL-COMPARE
-- A `Bool` compared with a `Bool` literal is the `Bool` or its negation,
-- and an `if` that gives the two literals is its condition or the
-- negation: the lint `bool-compare` says so. Its fix is proved equal by
-- `Bool.beqTrue`, `Bool.beqFalse`, `Bool.ifTrueElseFalse` and
-- `Bool.ifFalseElseTrue`, not by conversion.
import Std (Bool, Nat)

def isDone (done: Bool): Bool := done == True

def isOpen (done: Bool): Bool := done == False

def both (a b: Bool): Bool := (a && b) == False

def small (n: Nat): Bool := if n == 3 then True else False

def other (n: Nat): Bool := if n == 3 then False else True
