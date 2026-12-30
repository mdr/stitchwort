-- expect-error: E-NOT-EMPTY
-- Indices kept in a compact form (a character, a text, a float, a number in a
-- pair) are compared by value, however each is written: none of these types is
-- empty. Pairs with `otherChar`, `otherText` and `otherNumber` in
-- accept/index-pairs-and-literals.sw.
import Std (Char, Float, Text)

type IsA: Char → Type = | A: IsA 'a'

type IsT: Text → Type = | T: IsT "ab"

type IsF: Float → Type = | F: IsF 0.5

type IsP: (Nat, Text) → Type = | P: IsP (1, "x")

def sameChar: IsA 'a' → Void
  | ()

def someChar (c: Char) (h: c.code = 97): IsA c → Void
  | ()

def joined: IsT ("a" ++ "b") → Void
  | ()

def fromList: IsT (MkText ['a', 'b']) → Void
  | ()

def squareRoot: IsF (Float.sqrt 0.25) → Void
  | ()

def floatSum: IsF (0.25 + 0.25) → Void
  | ()

def sumInPair: IsP (0 + 1, "x") → Void
  | ()

def someNumberInPair (n: Nat): IsP (n, "x") → Void
  | ()
