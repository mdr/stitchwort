-- A call whose function is worked out by an expression, `(if quiet then askTwice else askOnce) ()`, in a place that needs a value: an operand of `+` or `==`, an interpolation, an argument whose parameter is a `Nat`, a scrutinee whose patterns take it apart. It runs there, as the same call by name does. In a place that takes a value of any type (`let _ := …`, an argument whose parameter's type is open, an item of a pair) it stays the computation, and nothing runs. `asks` counts the questions each function asks: each theorem shows the count beside the function.
import Std (Bool, Nat, Text)

ability Ask where
  ask: () → {Ask} Nat

def askOnce(): {Ask} Nat := ask()

def askTwice(): {Ask} Nat := ask() + ask()

def add (a b: Nat): Nat := a + b

def first (kept: a) (dropped: b): a := kept

-- How often `program` asks; each question is answered with 3.
def asks (program: () → {Ask} a): Nat :=
  handle program() with
    | return _ => 0
    | ask(), resume => resume 3 + 1

def operand (quiet: Bool): {Ask} Nat := 1 + (if quiet then askTwice else askOnce) ()

theorem operandAsks: asks (() => operand True) = 2 := byComputing

def equalTo (quiet: Bool): {Ask} Bool := (if quiet then askTwice else askOnce) () == 6

theorem equalToAsks: asks (() => equalTo True) = 2 := byComputing

def interpolated (quiet: Bool): {Ask} Text := "${(if quiet then askTwice else askOnce) ()}"

theorem interpolatedAsks: asks (() => interpolated True) = 2 := byComputing

def argument (quiet: Bool): {Ask} Nat := add 1 ((if quiet then askTwice else askOnce) ())

theorem argumentAsks: asks (() => argument True) = 2 := byComputing

def scrutinee (quiet: Bool): {Ask} Nat := match (if quiet then askTwice else askOnce) () with
  | 0 => 0
  | n => n

theorem scrutineeAsks: asks (() => scrutinee True) = 2 := byComputing

def ignored (quiet: Bool): {Ask} Nat :=
  let _ := (if quiet then askTwice else askOnce) ()
  ask()

theorem ignoredAsks: asks (() => ignored True) = 1 := byComputing

def openArgument (quiet: Bool): {Ask} Nat := first (ask()) ((if quiet then askTwice else askOnce) ())

theorem openArgumentAsks: asks (() => openArgument True) = 1 := byComputing

def item (quiet: Bool): {Ask} Nat := first (ask()) ((if quiet then askTwice else askOnce) (), 2)

theorem itemAsks: asks (() => item True) = 1 := byComputing
