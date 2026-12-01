-- expect-error: E-ABILITY
-- `double` leaves the row open, `parse` makes it `{Fail}`, so the
-- composition performs `Fail`, which a pure function can't.

import Std (Fail)

def compose (g: b → {e} c) (f: a → {e} b): a → {e} c := x => g (f x)

def double (n: Nat): Nat := n * 2

def parse (t: Text): {Fail} Nat := if t == "1" then 1 else Fail.fail "not one"

def doubleParsed (t: Text): Nat := compose double parse t
