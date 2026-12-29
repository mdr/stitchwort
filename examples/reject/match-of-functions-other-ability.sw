-- expect-error: E-ABILITY
-- The abilities of the arms are those the place has, whichever arm it is
-- (SW-8227).
import Std (Emit, Fail, Nat, Text)

def small (n: Nat): {Fail} Nat := if n > 9 then Fail.fail "big" else n
def told (n: Nat): {Emit Text} Nat := (Emit.emit "told"; n)

def apply (f: Nat → {e} Nat) (n: Nat): {e} Nat := f n

def quiet (b: Bool): Nat := apply (match b with | True => (k => small k) | False => (k => k)) 3
def other (b: Bool): {Fail} Nat := apply (match b with | True => (k => small k) | False => (k => told k)) 3
