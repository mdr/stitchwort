-- What parking costs (docs/proposals/concurrency.md §1): the scheduler of
-- scheduler.sw, measured. `main` runs `requests` requests that each ask for
-- `quotes` quotes from under `depth` waiting calls and `handlers` handlers,
-- either all parked together or one after another, and prints the total.
-- The figures in the paper come from this file built with
-- `stitchwort build --native --optimize`, the five numbers in `main` varied.
namespace Parking

import Std (IO, List, Nat, State)

ability Courier where
  quote: Nat → {Courier} Nat

type Parked = | Done (result: Nat) | Waiting (grams: Nat) (rest: Nat → Parked)

def start (request: () → {Courier} Nat): Parked :=
  handle request() with
    | return result => Done result
    | Courier.quote grams, resume => Waiting grams (answer => resume answer)

def alone (request: () → {Courier} Nat): Nat :=
  handle request() with
    | return result => result
    | Courier.quote grams, resume => resume (grams + 1)

-- One pass over the queue: each waiting request gets its answer and runs to
-- its next quote; the finished ones' results are added up.
def round: List Parked → Nat → (List Parked, Nat)
  | [], total => ([], total)
  | [Done result, ..others], total => round others (total + result)
  | [Waiting grams rest, ..others], total =>
    let next := rest (grams + 1)
    let (waiting, sum) := round others total
    ([next, ..waiting], sum)

def drain (queue: List Parked) (total: Nat): {Partial} Nat := match queue with
  | [] => total
  | _ =>
    let (waiting, sum) := round queue total
    drain waiting.reverse sum

-- `quotes` quotes in a row, each fed the last one's answer.
def ask: Nat → Nat → {Courier} Nat
  | 0, grams => grams
  | Succ more, grams => ask more (Courier.quote grams)

-- The quotes, asked from under `depth` calls that each wait to add one.
def under: Nat → Nat → Nat → {Courier} Nat
  | 0, quotes, grams => ask quotes grams
  | Succ depth, quotes, grams => 1 + under depth quotes grams

-- The same, from inside `handlers` state handlers as well.
def inside: Nat → Nat → Nat → Nat → {Courier} Nat
  | 0, depth, quotes, grams => under depth quotes grams
  | Succ handlers, depth, quotes, grams => State.eval grams (() => inside handlers depth quotes grams + State.get ())

def request (handlers depth quotes id: Nat) (): {Courier} Nat := inside handlers depth quotes id

def together (handlers depth quotes requests: Nat): {Partial} Nat :=
  drain ((List.range 0 requests).map (id => start (request handlers depth quotes id))) 0

def apart: Nat → Nat → Nat → Nat → Nat → Nat
  | handlers, depth, quotes, 0, total => total
  | handlers, depth, quotes, Succ id, total =>
    apart handlers depth quotes id (total + alone (request handlers depth quotes id))

test "parked together or one by one, the same total" := together 2 3 4 10 == apart 2 3 4 10 0

def main(): {IO, Partial} () :=
  let requests := 1000
  let quotes := 1
  let depth := 0
  let handlers := 0
  let parked := 1
  let total := if parked == 1 then together handlers depth quotes requests else apart handlers depth quotes requests 0
  IO.print "${total}"
