-- expect-error: E-DUPLICATE
-- A row has one `Throw`: the note says the two ways to write a function
-- that stops with two types of error (SW-7859).
import Std (Throw)

type Refusal = | TooHeavy | NoSuchParcel

type Down = { service: Text }

def weigh (grams: Nat): {Throw Refusal, Throw Down} Nat :=
  if grams > 1000 then Throw.throw TooHeavy else grams
