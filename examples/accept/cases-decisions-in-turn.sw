-- A handler makes its second decision only once the first came out one way:
-- `zoneOf` is asked inside the arm where `grams` gave a weight. One `match` on
-- both doesn't find the second (`examples/reject/match-two-decisions-at-once.sw`);
-- `cases` takes the decisions in the program's order, so plain `cases` proves
-- a rule about the handler's answer (SW-7751).
import Std (Nat, Option, Result, Throw)

type Refusal = | NoWeight | NoZone

type Zone = | Near | Far

def grams (n: Nat): Option Nat := if n > 0 ∧ n ≤ 30000 then Some n else None

def zoneOf (code: Nat): Option Zone :=
  if code < 10 then Some Near
  else if code < 20 then Some Far
  else None

def price (n code: Nat): {Throw Refusal} Nat :=
  let Some weight := grams n else Throw.throw NoWeight
  let Some zone := zoneOf code else Throw.throw NoZone
  match zone with
    | Near => 350 + weight / 100
    | Far => 900 + weight / 100

theorem neverOver ∀ (n code pence: Nat) (answered: Throw.toResult (() => price n code) = Ok pence): pence ≤ 1200 :=
  cases
