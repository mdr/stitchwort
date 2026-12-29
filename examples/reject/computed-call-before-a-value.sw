-- expect-error: E-ABILITY
-- A call whose function is worked out by an expression, beside a number: it runs where it is written, whether the number is after it or before, so a function that may not ask is refused in both.
import Std (Bool, List, Nat)

ability Ask where
  ask: () → {Ask} Nat

def askOnce(): {Ask} Nat := ask()

def askTwice(): {Ask} Nat := ask() + ask()

def ignore (value: a): Nat := 1

def callFirst (quiet: Bool) (n: Nat): Nat := [(if quiet then askTwice else askOnce) (), n].length

def valueFirst (quiet: Bool) (n: Nat): Nat := [n, (if quiet then askTwice else askOnce) ()].length

def branchFirst (quiet asked: Bool) (n: Nat): Nat :=
  ignore (if asked then (if quiet then askTwice else askOnce) () else n)

def branchLast (quiet asked: Bool) (n: Nat): Nat :=
  ignore (if asked then n else (if quiet then askTwice else askOnce) ())

-- In a list at the end of a branch, and given back by `same`.
def same (value: a): a := value

def listBranchFirst (quiet asked: Bool) (n: Nat): Nat :=
  ignore (if asked then [(if quiet then askTwice else askOnce) ()] else [n])

def givenBackFirst (quiet: Bool) (n: Nat): Nat := [same ((if quiet then askTwice else askOnce) ()), n].length

def givenBackLast (quiet: Bool) (n: Nat): Nat := [n, same ((if quiet then askTwice else askOnce) ())].length

-- Inside a list that a method gives back, nothing runs the call: it has to be run first, and the error says so in both orders.
def insideFirst (quiet: Bool) (n: Nat): {Ask} Nat := [[(if quiet then askTwice else askOnce) ()].reverse, [n]].length

def insideLast (quiet: Bool) (n: Nat): {Ask} Nat := [[n], [(if quiet then askTwice else askOnce) ()].reverse].length
