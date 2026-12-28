-- expect-error: E-UNKNOWN-FIELD
-- A field that a value hasn't got, wanted by a plain function of an argument that is a computed call, whose function only an expression says: the message is that of the same call by name, not that the function may perform `Ask` (SW-8924).
import Std (Nat)

ability Ask where
  ask: () → {Ask} Nat

def askOnce (n: Nat): {Ask} Nat := Ask.ask () + n

def askTwice (n: Nat): {Ask} Nat := Ask.ask () + Ask.ask () + n

def into (x: a) (f: a → b): b := f x

def byName (n: Nat): {Ask} Nat := into (askTwice n) (v => v.nosuch 1)

def computed (quiet: Bool) (n: Nat): {Ask} Nat := into ((if quiet then askTwice else askOnce) n) (v => v.nosuch 1)

def wrongArgument (quiet: Bool) (n: Nat): {Ask} Nat := into ((if quiet then askTwice else askOnce) n) (v => v.max "a")

-- Here the function does perform, itself.
def performsToo (quiet: Bool) (n: Nat): {Ask} Nat :=
  into ((if quiet then askTwice else askOnce) n) (v => v.max (Ask.ask ()))
