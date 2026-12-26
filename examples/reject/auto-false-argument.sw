-- expect-error: E-AUTO-FALSE
-- A false condition that is about one of a call's arguments is marked at
-- that argument, wherever it is written, before a pipe too; one about several
-- is marked at the whole call.
def small (label: Text) (n: Nat) [auto fits: n < 10]: Nat := n

def ordered (low high: Nat) [auto fits: low ≤ high]: Nat := high

def second: Nat := small "a long label" 20

def named: Nat := small (n := 30) (label := "first in the definition")

def several: Nat := ordered 3 2

def tiny (n: Nat) [auto fits: n < 10]: Nat := n

def piped: Nat := 40 |> tiny
