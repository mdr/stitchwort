-- expect-error: E-UNKNOWN-NAME
-- A capital starts a constructor's name inside a pattern too: the error says
-- to write the name with a small letter, as for `let T := …`.
import Std (Nat)

type Point = { x: Nat, y: Nat }

def second (pair: (Nat, Nat)): Nat := let (A, b) := pair; b

def inner (pair: (Nat, (Nat, Nat))): Nat := let (a, (Match, _)) := pair; a

def across (point: Point): Nat := let { x = X, y } := point; y

def applied (pair: (Nat, Nat)): Nat := ((A, b) => b) pair
