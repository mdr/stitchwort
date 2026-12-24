-- expect-error: E-ABILITY
-- A call whose function is worked out by an expression, as a last line or as the value of a `let` with a type, where the enclosing function lacks the ability it performs: the message is the one the same call by name gets (`byName`).
import Std (Fail, IO, Nat, Text)

def failing (reason: Text): {Fail} Nat := Fail.fail reason

def passing (reason: Text): {Fail} Nat := 5

def byName (c: Nat): {IO} Nat :=
  IO.print "a"
  failing "x"

def lastLine (c: Nat): {IO} Nat :=
  IO.print "a"
  (if c == 0 then failing else passing) "x"

def typedLet (c: Nat): {IO} Nat :=
  let r: Nat := (if c == 0 then failing else passing) "x"
  r
