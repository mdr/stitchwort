-- expect-error: E-INDEX-STUCK
-- An index that computes to a compact value only for some arguments: whether
-- the constructor can be here isn't known, so it isn't left out. Pairs with
-- `otherText` and `otherNumber` in accept/index-pairs-and-literals.sw.
import Std (Text)

type IsT: Text → Type = | T: IsT "ab"

type IsP: (Nat, Text) → Type = | P: IsP (1, "x")

def rebuiltText (t: Text): IsT (MkText t.chars) → Void
  | ()

def joined (t: Text): IsT (t ++ "b") → Void
  | ()

def rebuiltPair (p: (Nat, Text)): IsP (p.fst, p.snd) → Void
  | ()

def halfOfPair (p: (Nat, Text)): IsP (p.fst, "x") → Void
  | ()
