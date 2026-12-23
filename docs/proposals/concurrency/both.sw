-- Two calls at once, under handlers (docs/proposals/concurrency.md §1.4).
-- `both` asks the scheduler to fork. The scheduler runs the rest of the
-- request twice, once as each branch, until each branch hands in its
-- result; then it runs the rest a third time with both results. A branch
-- therefore has every handler the request had at the fork, as its own copy.
namespace Both

import Std (Empty, List, Nat, State, Text)

type Side = | First | Second | Joined (first: Nat) (second: Nat)

ability Host where
  -- the courier's price for this many grams
  quote: Nat → {Host} Nat

  -- the tax on this many pence
  tax: Nat → {Host} Nat

  -- answered three times: as each branch, then with both results
  fork: () → {Host} Side

  -- a branch's result; the branch ends here
  finish: Nat → {Host} Empty

def both (first second: () → {Host | e} Nat): {Host | e} (Nat, Nat) := match Host.fork () with
  | First => Empty.absurd (Host.finish (first()))
  | Second => Empty.absurd (Host.finish (second()))
  | Joined a b => (a, b)

--| A request, or a branch of one, stopped at an operation or ended.
type Parked (a: Type): Type =
  | Done (result: a)
  | Finished (result: Nat)
  | AtQuote (grams: Nat) (rest: Nat → Parked a)
  | AtTax (pence: Nat) (rest: Nat → Parked a)
  | AtFork (rest: Side → Parked a)

def start (request: () → {Host} a): Parked a :=
  handle request() with
    | return result => Done result
    | Host.quote grams, resume => AtQuote grams (answer => resume answer)
    | Host.tax pence, resume => AtTax pence (answer => resume answer)
    | Host.fork (), resume => AtFork (side => resume side)
    | Host.finish result, _ => Finished result

--| Answers the call a branch waits at, noting it in the trace.
def answer: Parked a → (Parked a, List Text)
  | AtQuote grams rest => (rest (grams * 2), ["quote answered"])
  | AtTax pence rest => (rest (pence / 5), ["tax answered"])
  | other => (other, [])

def asked: Parked a → List Text
  | AtQuote _ _ => ["quote asked"]
  | AtTax _ _ => ["tax asked"]
  | _ => []

--| Runs a request with at most one fork, both branches waiting at once: the
--| second branch's call is answered first. A branch that ends the whole
--| request (a `Throw` handler ran in it) gives the request's answer, and the
--| other branch is dropped.
def run (request: () → {Host} a): {Partial} (a, List Text) := drive (start request) []

def drive (parked: Parked a) (trace: List Text): {Partial} (a, List Text) := match parked with
  | Done result => (result, trace)
  -- a `finish` outside a fork: `both` never performs one, and this sketch has no answer for it
  | Finished _ => drive parked trace
  | AtFork rest =>
    let first := rest First
    let second := rest Second
    let (second', t2) := answer second
    let (first', t1) := answer first
    let after := trace ++ asked first ++ asked second ++ t2 ++ t1
    match (first', second') with
      | (Finished a, Finished b) => drive (rest (Joined a b)) after
      | (Done result, _) => (result, after ++ ["first branch ended the request"])
      | (_, Done result) => (result, after ++ ["second branch ended the request"])
      | _ => drive first' after
  | waiting =>
    let (next, t) := answer waiting
    drive next (trace ++ asked waiting ++ t)

ability Throw where
  raise: Text → {Throw} Empty

def caught (prog: () → {Throw | e} Text): {e} Text :=
  handle prog() with
    | return result => result
    | Throw.raise why, _ => "refused: ${why}"

-- The service: the price and the tax on a nominal 100 pence, asked for
-- together; a count of calls is kept in a `State` handler around it all.
def book (grams: Nat) (): {Host} Text := caught (() =>
  let (calls, (price, tax)) := State.run 0 (() =>
    both
      (() =>
        State.modify (calls => calls + 1)
        if grams > 30000 then Empty.absurd (Throw.raise "too heavy") else Host.quote grams)
      (() =>
        State.modify (calls => calls + 1)
        Host.tax 100))
  "price ${price}, tax ${tax}, calls counted ${calls}")

test "both calls are out before either is answered" :=
  (run (book 10)).snd == ["quote asked", "tax asked", "tax answered", "quote answered"]

test "state changed inside a branch ends with the branch" := (run (book 10)).fst == "price 20, tax 20, calls counted 0"

test "a failure in one branch ends the request, through the request's own handler" :=
  run (book 50000) == ("refused: too heavy", ["tax asked", "tax answered", "first branch ended the request"])
