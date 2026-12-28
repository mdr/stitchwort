-- expect-error: E-PARTIAL
-- A partial definition's call of itself, or of one defined together with it,
-- in a local function whose type doesn't say `Partial`: the error names it as
-- it is written, not by the request the call becomes.
import Std (Nat)

def countdown (n: Nat): {Partial} Nat :=
  def again (k: Nat): Nat := countdown k
  if n = 0 then again 1 else countdown (n - 1)

def even (n: Nat): {Partial} Nat :=
  def half (k: Nat): Nat := odd k
  if n = 0 then half 1 else odd (n - 1)

def odd (n: Nat): {Partial} Nat := if n = 0 then 0 else even (n - 1)
