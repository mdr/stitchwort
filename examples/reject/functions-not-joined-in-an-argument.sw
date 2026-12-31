-- expect-error: E-TYPE-MISMATCH
-- `takes` wants a function that performs `Zed` only, whatever the list's
-- functions perform: a wider list doesn't help, and the error is the
-- argument's (SW-9208).
import Std (List, Nat, Text)

ability Zed where
  zed: () → {Zed} Nat

ability Amb where
  amb: () → {Amb} Nat

def onlyZed (n: Nat): {Zed} Nat := zed() + n

def ambText (t: Text): {Amb} Text := "${t}${amb()}"

def takes (f: Text → {Zed} Text) (n: Nat): {Zed} Nat := (f "").length + n

def both (): Nat := [onlyZed, takes ambText].length
