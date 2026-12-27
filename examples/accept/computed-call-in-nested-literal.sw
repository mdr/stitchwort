-- A call whose function is worked out by an expression, `(if quiet then askTwice else askOnce) ()`, as an item of a list that is itself inside something: another list, a comparison, the receiver of a method. What is beside that list says that its items are numbers, so the call runs where it is written, as the same call by name does. Where nothing says so (`alone`), it stays a computation, and nothing runs. `asks` counts the questions a function asks: each theorem shows the count beside the function.
import Std (Bool, List, Nat, Option)

ability Ask where
  ask: () → {Ask} Nat

def askOnce(): {Ask} Nat := ask()

def askTwice(): {Ask} Nat := ask() + ask()

-- How often `program` asks; each question is answered with 3.
def asks (program: () → {Ask} a): Nat :=
  handle program() with
    | return _ => 0
    | ask(), resume => resume 3 + 1

def besideList (quiet: Bool): {Ask} Nat := [[1], [(if quiet then askTwice else askOnce) ()]].length

theorem besideListAsks: asks (() => besideList True) = 2 := byComputing

def besideOption (quiet: Bool): {Ask} Nat := [Some 1, None, Some ((if quiet then askTwice else askOnce) ())].length

theorem besideOptionAsks: asks (() => besideOption True) = 2 := byComputing

def compared (quiet: Bool) (answers: List Nat): {Ask} Bool := [(if quiet then askTwice else askOnce) ()] == answers

theorem comparedAsks: asks (() => compared True [6]) = 2 := byComputing

def sorted (quiet: Bool) (answer: Nat): {Ask} List Nat := [(if quiet then askTwice else askOnce) (), answer].sort

theorem sortedAsks: asks (() => sorted True 4) = 2 := byComputing

def alone (quiet: Bool): {Ask} Nat := [[(if quiet then askTwice else askOnce) ()]].length

theorem aloneAsks: asks (() => alone True) = 0 := byComputing
