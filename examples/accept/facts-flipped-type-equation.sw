-- `byFacts` turns a fact round for a goal that is the fact flipped, also
-- when the equation is between types, whose type is `Type`, in `Type 1`:
-- `Eq.flipped` takes its type in `Type`, so the flip is built with `J`.

type Box (a: Type) = | MkBox (x: a)

def okBool (b: Box Nat) (p: Box Nat = Box Bool): Nat := 0

def flippedTypes (h0: Box Bool = Box Nat): Nat := okBool (MkBox 3) (byFacts)

theorem flippedTypeTheorem ∀ (h: Box Bool = Box Nat): Box Nat = Box Bool := byFacts

theorem flippedNumbers ∀ (x y: Nat) (h: x = y): y = x := byFacts
