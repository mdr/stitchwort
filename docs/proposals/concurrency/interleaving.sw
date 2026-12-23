-- What interleaved requests see (docs/proposals/concurrency.md §1 and §4).
-- The scheduler here takes a schedule, the list of which request moves next,
-- so a test chooses the order. Two operations park a request: a courier's
-- quote, which is private to the request, and a ticket number, which all
-- requests draw from one counter.
namespace Interleaving

import Std (List, Nat, State, Text)

ability Host where
  -- the price in pence, or why there is none
  quote: Nat → {Host} Result Nat Text

  -- the next number from a counter that every request shares
  ticket: () → {Host} Nat

--| A request that has finished or is stopped at an operation, with the rest
--| of itself.
type Parked (a: Type): Type =
  | Done (result: a)
  | AtQuote (grams: Nat) (rest: Result Nat Text → Parked a)
  | AtTicket (rest: Nat → Parked a)

def start (request: () → {Host} a): Parked a :=
  handle request() with
    | return result => Done result
    | Host.quote grams, resume => AtQuote grams (answer => resume answer)
    | Host.ticket (), resume => AtTicket (ticket => resume ticket)

--| Answers the operation a request waits at and runs it to its next one.
--| The counter is the next ticket to hand out.
def move: Parked a → Nat → (Parked a, Nat)
  | Done result, counter => (Done result, counter)
  | AtQuote grams rest, counter => (rest (Ok grams), counter)
  | AtTicket rest, counter => (rest counter, counter + 1)

def moveAt: List (Parked a) → Nat → Nat → (List (Parked a), Nat)
  | [], _, counter => ([], counter)
  | [first, ..others], 0, counter =>
    let (moved, after) := move first counter
    ([moved, ..others], after)
  | [first, ..others], Succ index, counter =>
    let (moved, after) := moveAt others index counter
    ([first, ..moved], after)

def finished: List (Parked a) → List (Option a)
  | [] => []
  | [Done result, ..others] => [Some result, ..finished others]
  | [_, ..others] => [None, ..finished others]

--| Moves the requests in the schedule's order. A request still waiting when
--| the schedule ends is dropped, and its answer is `None`: the rest of it
--| never runs.
def runIn (schedule: List Nat) (requests: List (() → {Host} a)): List (Option a) :=
  let step := (state: (List (Parked a), Nat)) (index: Nat) => moveAt state.fst index state.snd
  finished (schedule.foldLeft (requests.map start, 0) step).fst

-- Requests

-- Shares nothing: two quotes, with its own running total kept in a `State`
-- handler inside the request.
def book (grams: Nat) (): {Host} Nat := State.eval 0 (() =>
  let Ok first := Host.quote grams else 0
  State.put first
  let Ok second := Host.quote (grams + 1) else 0
  State.get () + second)

-- Shares the counter: its answer is its ticket.
def queue (): {Host} Nat :=
  let Ok _ := Host.quote 1 else 0
  Host.ticket ()

-- Says what happened to it.
def careful (): {Host} Text := match Host.quote 5 with
  | Ok pence => "paid ${pence}"
  | Err why => "released the connection: ${why}"

test "requests that share nothing: every order gives the same answers" :=
  runIn [0, 0, 1, 1] [book 10, book 20] == [Some 21, Some 41]
    ∧ runIn [1, 0, 0, 1] [book 10, book 20] == [Some 21, Some 41]
    ∧ runIn [0, 1, 1, 0] [book 10, book 20] == [Some 21, Some 41]

test "state inside a request is its own, and survives being parked" :=
  runIn [0, 1, 2, 2, 1, 0] [book 1, book 100, book 1000] == [Some 3, Some 201, Some 2001]

test "requests that share a counter: the order shows" :=
  runIn [0, 1, 0, 1] [queue, queue] == [Some 0, Some 1] ∧ runIn [0, 1, 1, 0] [queue, queue] == [Some 1, Some 0]

test "a request the schedule never comes back to is dropped" := runIn [0, 0] [book 10, book 20] == [Some 21, None]

def answerTwice (request: () → {Host} Nat): List (Option Nat) := match start request with
  | AtQuote grams rest => finished [(move (rest (Ok 1)) 0).fst, (move (rest (Ok 50)) 0).fst]
  | _ => []

test "a parked request answered twice runs twice, each from where it stopped" :=
  answerTwice (book 10) == [Some 12, Some 61]

def cancel (request: () → {Host} Text): Option Text := match start request with
  | AtQuote grams rest => (finished [rest (Err "cancelled")]).head.flatten
  | _ => None

test "cancelled by answering with a failure: the request's own cleanup runs" :=
  cancel careful == Some "released the connection: cancelled"

--| Answering a quote leaves the shared counter alone, whatever the rest of
--| the request is: the step on which "requests that only ask for quotes get
--| the same answers in every order" rests.
theorem quoteKeepsCounter ∀ (grams: Nat) (rest: Result Nat Text → Parked a) (counter: Nat):
    (move (AtQuote grams rest) counter).snd = counter :=
  byComputing

--| A request's next state after a quote doesn't depend on the counter.
theorem quoteIgnoresCounter ∀ (grams: Nat) (rest: Result Nat Text → Parked a) (one other: Nat):
    (move (AtQuote grams rest) one).fst = (move (AtQuote grams rest) other).fst :=
  byComputing
