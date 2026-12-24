-- expect-error: E-TYPE-MISMATCH
-- A handler's `resume` returns a computation still to be run, so it isn't
-- kept as a function to a value as it is. The message says so without the
-- computation type's own names, and shows the function to write
-- (accept/resume-kept-by-calling.sw).

ability Courier where
  quote: Nat → {Courier} Nat

type Parked (a: Type): Type =
  | Done (result: a)
  | Waiting (grams: Nat) (rest: Nat → Parked a)

def start (request: () → {Courier} a): Parked a :=
  handle request() with
    | return result => Done result
    | Courier.quote grams, resume => Waiting grams resume
