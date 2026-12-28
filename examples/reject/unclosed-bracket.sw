-- expect-error: E-PARSE
-- A bracket nothing closes gets a label, where the declaration ends and where
-- a new line starts a statement: the innermost, where several are open.
def g (n: Nat): Nat := n

def round (n: Nat): Nat := g (n + 1

def square (n: Nat): List Nat := [g (n), 2

type Curly = { size: Nat

def newLine (n: Nat): Nat :=
  let y := g (g (n) + 2
  y

def inner (n: Nat): List Nat := [g (n + 1

def otherBracket (n: Nat): List Nat := [g (n + 1]
