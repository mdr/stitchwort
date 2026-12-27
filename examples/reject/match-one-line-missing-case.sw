-- expect-error: E-NONEXHAUSTIVE
-- A `match` of one arm is on one line, as `fmt` prints it: the case it lacks
-- is offered as an arm there too (SW-8632).
import Std (List, Nat, Option)

def count (o: Option Nat): Nat := match o with | Some n => n

def inBrackets (o: Option Nat): Nat := 1 + (match o with | Some n => n)

def inALambda (o: Option Nat): List Nat := [1].map (x => match o with | Some n => n + x)
