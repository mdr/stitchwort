-- A handler's `resume` is kept as a function to a value by a function that
-- calls it: a parked request is then an ordinary value
-- (reject/resume-kept-as-function.sw).

ability Courier where
  quote: Nat → {Courier} Nat

type Parked (a: Type): Type =
  | Done (result: a)
  | Waiting (grams: Nat) (rest: Nat → Parked a)

def start (request: () → {Courier} a): Parked a :=
  handle request() with
    | return result => Done result
    | Courier.quote grams, resume => Waiting grams (answer => resume answer)

def answered (parked: Parked a) (answer: Nat): Parked a := match parked with
  | Done result => Done result
  | Waiting _ rest => rest answer
