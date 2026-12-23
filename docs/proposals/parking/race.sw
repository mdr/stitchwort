-- A planted race, and a test that finds it by trying every order
-- (docs/proposals/parking-experiment.md §4). Two requests want the last seat.
-- The careless one asks how many are left and then takes one, two operations
-- with a park between them; the careful one asks for both in one operation.
namespace Race

import Std (List, Nat, Option, Text)

ability Host where
  -- the price in pence; the slow call
  quote: Nat → {Host} Nat

  seatsLeft: () → {Host} Nat

  -- takes a seat, whether or not one is left
  take: () → {Host} ()

  -- takes a seat if one is left, and says whether it did
  takeIfLeft: () → {Host} Bool

type Parked (a: Type): Type =
  | Done (result: a)
  | AtQuote (grams: Nat) (rest: Nat → Parked a)
  | AtSeatsLeft (rest: Nat → Parked a)
  | AtTake (rest: () → Parked a)
  | AtTakeIfLeft (rest: Bool → Parked a)

def start (request: () → {Host} a): Parked a :=
  handle request() with
    | return result => Done result
    | Host.quote grams, resume => AtQuote grams (answer => resume answer)
    | Host.seatsLeft (), resume => AtSeatsLeft (answer => resume answer)
    | Host.take (), resume => AtTake (answer => resume answer)
    | Host.takeIfLeft (), resume => AtTakeIfLeft (answer => resume answer)

--| What the requests share: the seats there were, and how many were taken.
type Hall = { seats: Nat, taken: Nat }

def Hall.left (hall: Hall): Nat := hall.seats - hall.taken

def Hall.oversold (hall: Hall): Bool := hall.seats < hall.taken

def move: Parked a → Hall → (Parked a, Hall)
  | Done result, hall => (Done result, hall)
  | AtQuote grams rest, hall => (rest grams, hall)
  | AtSeatsLeft rest, hall => (rest hall.left, hall)
  | AtTake rest, hall => (rest (), { hall | taken = hall.taken + 1 })
  | AtTakeIfLeft rest, hall =>
    if hall.left == 0 then (rest False, hall) else (rest True, { hall | taken = hall.taken + 1 })

def moveAt: List (Parked a) → Nat → Hall → (List (Parked a), Hall)
  | [], _, hall => ([], hall)
  | [first, ..others], 0, hall =>
    let (moved, after) := move first hall
    ([moved, ..others], after)
  | [first, ..others], Succ index, hall =>
    let (moved, after) := moveAt others index hall
    ([first, ..moved], after)

def waiting: List (Parked a) → Nat → List Nat
  | [], _ => []
  | [Done _, ..others], index => waiting others (index + 1)
  | [_, ..others], index => [index, ..waiting others (index + 1)]

--| One way the requests were interleaved: which request moved at each step,
--| and the hall at the end.
type Run = { order: List Nat, hall: Hall }

--| Every way to interleave the requests, each run until all have answered (or
--| for `steps` moves). `order` is the moves so far, newest first.
def everyOrder: Nat → List Nat → List (Parked a) → Hall → List Run
  | 0, order, _, hall => [{ order = order.reverse, hall }]
  | Succ steps, order, requests, hall =>
    match waiting requests 0 with
      | [] => [{ order = order.reverse, hall }]
      | indexes => indexes.flatMap (index =>
        let (moved, after) := moveAt requests index hall
        everyOrder steps [index, ..order] moved after)

def runs (seats: Nat) (requests: List (() → {Host} a)): List Run :=
  everyOrder 100 [] (requests.map start) { seats, taken = 0 }

--| The first order in which more seats were taken than there were.
def oversoldIn (seats: Nat) (requests: List (() → {Host} a)): Option (List Nat) :=
  (runs seats requests).find (.hall.oversold) |> .map .order

def careless (): {Host} Text :=
  let _ := Host.quote 1
  if Host.seatsLeft () == 0 then "full"
  else
    Host.take ()
    "booked"

def careful (): {Host} Text :=
  let _ := Host.quote 1
  if Host.takeIfLeft () then "booked" else "full"

def inOrder (order: List Nat) (seats: Nat) (requests: List (() → {Host} a)): Hall :=
  let step := (state: (List (Parked a), Hall)) (index: Nat) => moveAt state.fst index state.snd
  (order.foldLeft (requests.map start, { seats, taken = 0 }) step).snd

test "one after the other, the careless requests look right" :=
  (inOrder [0, 0, 0, 1, 1] 1 [careless, careless]).taken == 1

test "every order: the careless pair oversell the last seat, and this is the first order that does" :=
  oversoldIn 1 [careless, careless] == Some [0, 0, 1, 1, 0, 1]

test "every order: the careful pair never oversell" :=
  oversoldIn 1 [careful, careful] == None ∧ (runs 1 [careful, careful]).all (.hall.taken == 1)

test "how many orders there are" :=
  (runs 1 [careless, careless]).length == 20
    ∧ (runs 1 [careful, careful]).length == 6
    ∧ (runs 1 [careful, careful, careful]).length == 90
    ∧ (runs 1 [careless, careless, careless]).length == 1152
