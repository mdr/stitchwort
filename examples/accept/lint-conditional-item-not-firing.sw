-- Conditionals that are not `if c => x`: an `else` that is not `[]`, a `then`
-- of two items, a spread of a list, a `++` next to a list literal
-- (a different term), a conditional on the left of a `++` (which elaborates as
-- another term), a proof binder, the guarded item itself, and a
-- declaration that allows the lint.
import Std (Nat, Bool, List)

def other (c: Bool) (a: Nat): List Nat := [a, ..(if c then [a] else [a + 1])]

def two (c: Bool) (a: Nat): List Nat := [a, ..(if c then [a, a + 1] else [])]

def spreadOf (c: Bool) (xs: List Nat): List Nat := [..(if c then xs else [])]

def literal (c: Bool) (a: Nat): List Nat := [a] ++ (if c then [a + 1] else [])

@[allow "if-name-unused"]
def binder (a: Nat): List Nat := [a, ..(if h: a > 0 then [a] else [])]

def written (c: Bool) (a: Nat): List Nat := [a, if c => a + 1]

def both (c: Bool) (xs: List Nat) (a: Nat): List Nat := [..xs, if c => a]

def onTheLeft (c: Bool) (xs: List Nat) (n: Nat): List Nat := (if c then [n] else []) ++ xs

def bothSides (c d: Bool) (n: Nat): List Nat := (if c then [n] else []) ++ (if d then [n + 1] else [])

@[allow "conditional-item"]
def allowed (c: Bool) (xs: List Nat) (a: Nat): List Nat := xs ++ (if c then [a] else [])
