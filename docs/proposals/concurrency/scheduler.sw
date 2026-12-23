-- The experiment of docs/proposals/concurrency.md §1: a scheduler written as
-- a handler. Each request runs until it asks the courier for a quote; the
-- rest of the request is kept as a value in a queue, and the scheduler
-- answers the waiting requests in whatever order it likes.
namespace Scheduler

import Std (IO, List, Nat, State, Text)

ability Courier where
  -- the price in pence of sending this many grams
  quote: Nat → {Courier} Nat

--| A request that has finished, or is stopped at a quote with the rest of
--| itself: `rest` takes the courier's answer.
type Parked (a: Type): Type =
  | Done (result: a)
  | Waiting (grams: Nat) (rest: Nat → Parked a)

--| Runs a request up to its first quote.
def start (request: () → {Courier} a): Parked a :=
  handle request() with
    | return result => Done result
    | Courier.quote grams, resume => Waiting grams (answer => resume answer)

--| What the courier answers: a penny a gram.
def price (grams: Nat): Nat := grams

--| One round: every waiting request is answered and runs to its next quote.
--| Finished ones are collected with the number they came in with.
def round: List (Nat, Parked a) → (List (Nat, Parked a), List (Nat, a))
  | [] => ([], [])
  | [(id, Done result), ..others] =>
    let (waiting, finished) := round others
    (waiting, [(id, result), ..finished])
  | [(id, Waiting grams rest), ..others] =>
    let next := rest (price grams)
    let (waiting, finished) := round others
    ([(id, next), ..waiting], finished)

--| Rounds until nothing waits, taking the queue backwards on every other
--| round so that requests are resumed in a different order each time.
def drain (queue: List (Nat, Parked a)) (finished: List (Nat, a)): {Partial} List (Nat, a) := match queue with
  | [] => finished
  | _ =>
    let (waiting, done) := round queue
    drain waiting.reverse (done ++ finished)

--| Every request started, then all of them run together to the end. The
--| answers come back sorted by request number.
def together (requests: List (() → {Courier} a)): {Partial} List (Nat, a) :=
  let parked := requests.withIndex.map (match | (id, request) => (id, start request))
  drain parked [] |> .sortOn .fst

--| The same requests one after another, each quote answered at once.
def alone (request: () → {Courier} a): a :=
  handle request() with
    | return result => result
    | Courier.quote grams, resume => resume (price grams)

-- A request: two quotes, then their sum.
def book (grams: Nat) (): {Courier} Nat :=
  let first := Courier.quote grams
  let second := Courier.quote (first + 1)
  first + second

test "together gives what alone gives" :=
  together [book 10, book 20, book 30] == [(0, alone (book 10)), (1, alone (book 20)), (2, alone (book 30))]
