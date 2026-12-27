-- expect-error: E-TYPE-MISMATCH
-- The mistake is `texts numbers`, whose argument isn't a list of texts. It is told, though the list beside it has a call whose function is worked out by an expression, which may be run or left as it is.
import Std (Bool, List, Nat, Text)

ability Ask where
  ask: () → {Ask} Nat

def askOnce(): {Ask} Nat := ask()

def askTwice(): {Ask} Nat := ask() + ask()

def texts (all: List Text): List Nat := []

def beside (quiet: Bool) (numbers: List Nat): {Ask} Nat :=
  [texts numbers, [(if quiet then askTwice else askOnce) ()]].length
