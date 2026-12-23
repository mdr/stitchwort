-- expect-error: E-ARITHMETIC
-- A false bound on a tariff whose bands are in the thousands, quoted by a
-- courier behind a handler: the true bound is £47.50, for 30 kg offshore.
-- The search tries the numbers the program and the statement compare
-- against, and one either side of each, so it reaches the band that breaks
-- the bound, far above the sizes its other random numbers grow to
-- (SW-7718).
import Std (Nat)

type Zone =
  | Mainland
  | Offshore

ability Courier where
  quote: (Zone, Nat) → {Courier} Nat

def byWeight (grams: Nat): Nat :=
  if grams ≤ 1000 then 350
  else if grams ≤ 5000 then 600
  else if grams ≤ 20000 then 1100
  else if grams ≤ 30000 then 3250
  else 9900

def tariff (prog: () → {Courier | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Courier.quote request, resume =>
      match request with
        | (Mainland, grams) => resume (byWeight grams)
        | (Offshore, grams) => resume (byWeight grams + 1500)

def quoted (zone: Zone) (grams: Nat): Nat := tariff (() => Courier.quote (zone, grams))

theorem noQuoteOver47Pounds ∀ (zone: Zone) (grams: Nat) (taken: grams ≤ 30000): quoted zone grams ≤ 4700 :=
  arithmetic
