-- A hypothesis whose type was written while an implicit argument was still
-- unknown is the same fact once the argument is known (SW-5661). In each
-- `use`, `a` is solved as `Nat` by `MkBox n` after the type of the
-- function's parameter (`Box a = …`, `p b = …`) was computed with the
-- unknown in it, so the hypothesis the lambda binds keeps the unknown.
-- Conversion reads a solved unknown as its solution, so `byFacts` and
-- `cases` still find the hypothesis.

import Std (Bool, Nat, Void)

type Box (a: Type) = | MkBox (x: a)

opaque def p [a: Type] (b: Box a): Bool := True

def needsBool (h: Box Nat = Box Bool): Nat := 0

def needsTrue (n: Nat) (h: p (MkBox n) = True): Nat := 0

def needsAbsurd (h: 1 = 2): Nat := 0

def needsVoid (v: Void): Nat := 0

-- The hypothesis is the goal.
def useFact [a: Type] (b: Box a) (k: Box a = Box Bool → Nat): Nat := 0

def factIsGoal (n: Nat): Nat := useFact (MkBox n) (h => needsBool (byFacts))

def useTest [a: Type] (b: Box a) (k: p b = True → Nat): Nat := 0

def testIsGoal (n: Nat): Nat := useTest (MkBox n) (h => needsTrue n (byFacts))

-- The hypothesis is the goal with its sides swapped.
def useFlipped [a: Type] (b: Box a) (k: True = p b → Nat): Nat := 0

def flippedIsGoal (n: Nat): Nat := useFlipped (MkBox n) (h => needsTrue n (byFacts))

-- The goal is a part of the hypothesis.
def useBoth [a: Type] (b: Box a) (k: (Box a = Box Bool ∧ 1 = 1) → Nat): Nat := 0

def partIsGoal (n: Nat): Nat := useBoth (MkBox n) (h => needsBool cases)

-- A hypothesis in scope is the premise of an implication.
def useImplication [a: Type] (b: Box a) (k: (Box a = Box Bool → 1 = 2) → Nat): Nat := 0

def premiseHolds (n: Nat) (h0: Box Nat = Box Bool): Nat := useImplication (MkBox n) (implies => needsAbsurd cases)

-- `P → Void` beside `P`.
def useNot [a: Type] (b: Box a) (k: (Box a = Box Bool → Void) → Nat): Nat := 0

def refuted (n: Nat) (h0: Box Nat = Box Bool): Nat := useNot (MkBox n) (no => needsVoid cases)

-- `e = True` beside `e = False`.
def clash (n: Nat) (isFalse: p (MkBox n) = False): Nat := useTest (MkBox n) (isTrue => needsVoid cases)

def clashByFacts (n: Nat) (isFalse: p (MkBox n) = False): Nat := useTest (MkBox n) (isTrue => needsVoid (byFacts))
