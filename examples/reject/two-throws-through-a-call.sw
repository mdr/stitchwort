-- expect-error: E-TYPE-MISMATCH
-- A function that throws its own error calls one that throws another: the
-- row would need `Throw` twice, and the note says the two ways out
-- (SW-7859).
import Std (Throw)

type Refusal = | TooHeavy | NoSuchParcel

type Down = { service: Text }

def rate (grams: Nat): {Throw Down} Nat :=
  if grams == 0 then Throw.throw { service = "rates" } else grams * 2

def price (grams: Nat): {Throw Refusal} Nat :=
  if grams > 1000 then Throw.throw TooHeavy else rate grams
