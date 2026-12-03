import Std (Char, Text, Float, Nat, List)
type IsA: Char → Type = | A: IsA 'a'
type IsT: Text → Type = | T: IsT "ab"
type IsF: Float → Type = | F: IsF 0.5
type IsP: (Nat, Text) → Type = | P: IsP (1, "x")

def bad1: IsA 'a' → Void
  | ()
def bad2: IsT ("a" ++ "b") → Void
  | ()
def bad3: IsF (Float.sqrt 0.25) → Void
  | ()
def bad4: IsT (MkText ['a', 'b']) → Void
  | ()
def bad5 (c: Char) (h: c.code = 97): IsA c → Void
  | ()
def bad6 (t: Text): IsT (MkText t.chars) → Void
  | ()
def bad7 (p: (Nat, Text)): IsP (p.fst, p.snd) → Void
  | ()
def bad8 (p: (Nat, Text)): IsP (p.fst, "x") → Void
  | ()
def bad9: IsF (0.25 + 0.25) → Void
  | ()
def bad10 (t: Text): IsT (t ++ "b") → Void
  | ()
def bad11: IsP (0 + 1, "x") → Void
  | ()
def bad12 (n: Nat): IsP (n, "x") → Void
  | ()
def ok1: IsA 'b' → Void
  | ()
def ok2: IsT "ac" → Void
  | ()
