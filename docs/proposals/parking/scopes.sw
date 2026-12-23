-- Scopes, failure and state across a park (docs/proposals/parking-experiment.md
-- §3). A request may open a transaction; the scheduler notes it against the
-- request, so it can close what a dropped request left open. What the request
-- itself means to do on its way out is another matter: that code never runs.
namespace Scopes

import Std (Empty, List, Nat, Option, State, Text)

ability Host where
  -- the price in pence, or why there is none; the one slow call
  quote: Nat → {Host} Result Nat Text

  -- opens this request's transaction
  begin: () → {Host} ()

  -- a row, kept back until the commit when a transaction is open
  write: Text → {Host} ()

  commit: () → {Host} ()

  info: Text → {Host} ()

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

ability Choose where
  either: () → {Choose} Bool

type Parked (a: Type): Type =
  | Done (result: a)
  | AtQuote (grams: Nat) (rest: Result Nat Text → Parked a)
  | AtBegin (rest: () → Parked a)
  | AtWrite (row: Text) (rest: () → Parked a)
  | AtCommit (rest: () → Parked a)
  | AtInfo (line: Text) (rest: () → Parked a)

def start (request: () → {Host} a): Parked a :=
  handle request() with
    | return result => Done result
    | Host.quote grams, resume => AtQuote grams (answer => resume answer)
    | Host.begin (), resume => AtBegin (answer => resume answer)
    | Host.write row, resume => AtWrite row (answer => resume answer)
    | Host.commit (), resume => AtCommit (answer => resume answer)
    | Host.info line, resume => AtInfo line (answer => resume answer)

--| A request as the scheduler holds it: the rest of it, and the rows of the
--| transaction it has open, if any.
type Slot (a: Type) = { request: Parked a, open: Option (List Text) }

type World = { rows: List Text, log: List Text }

def World.empty: World := { rows = [], log = [] }

def World.say (world: World) (line: Text): World := { world | log = world.log ++ [line] }

--| Answers the operation the request waits at and runs it to its next one.
def Slot.move (slot: Slot a) (world: World): (Slot a, World) := match (slot.request, slot.open) with
  | (Done _, _) => (slot, world)
  | (AtQuote grams rest, _) => ({ slot | request = rest (Ok grams) }, world)
  | (AtBegin rest, _) => ({ request = rest (), open = Some [] }, world)
  | (AtWrite row rest, Some rows) => ({ request = rest (), open = Some (rows ++ [row]) }, world)
  | (AtWrite row rest, None) => ({ slot | request = rest () }, { world | rows = world.rows ++ [row] })
  | (AtCommit rest, Some rows) => ({ request = rest (), open = None }, { world | rows = world.rows ++ rows })
  | (AtCommit rest, None) => ({ slot | request = rest () }, world)
  | (AtInfo line rest, _) => ({ slot | request = rest () }, world.say line)

--| What the scheduler does with a request it is finished with: a transaction
--| still open is rolled back, whether the request ended or was dropped.
def Slot.close (slot: Slot a) (world: World): World := match (slot.request, slot.open) with
  | (_, None) => world
  | (Done _, Some rows) => world.say "ended inside its transaction: ${rows.length} rows rolled back"
  | (_, Some rows) => world.say "dropped while parked: ${rows.length} rows rolled back"

def moveAt: List (Slot a) → Nat → World → (List (Slot a), World)
  | [], _, world => ([], world)
  | [first, ..others], 0, world =>
    let (moved, after) := first.move world
    ([moved, ..others], after)
  | [first, ..others], Succ index, world =>
    let (moved, after) := moveAt others index world
    ([first, ..moved], after)

def answers: List (Slot a) → List (Option a)
  | [] => []
  | [slot, ..others] =>
    match slot.request with
      | Done result => [Some result, ..answers others]
      | _ => [None, ..answers others]

--| The slots moved in the schedule's order.
def moveIn (schedule: List Nat) (slots: List (Slot a)) (world: World): (List (Slot a), World) :=
  let step := (state: (List (Slot a), World)) (index: Nat) => moveAt state.fst index state.snd
  schedule.foldLeft (slots, world) step

--| The slots moved in the schedule's order, then all closed: the answers
--| (`None` for a request still parked, which is dropped) and the world.
def finish (schedule: List Nat) (slots: List (Slot a)) (world: World): (List (Option a), World) :=
  let (moved, after) := moveIn schedule slots world
  (answers moved, moved.foldLeft after (soFar slot => slot.close soFar))

def slot (request: () → {Host} a): Slot a := { request = start request, open = None }

def runIn (schedule: List Nat) (requests: List (() → {Host} a)): (List (Option a), World) :=
  finish schedule (requests.map slot) World.empty

-- Requests

--| A scope written in the request: begin before, commit after.
def transaction (body: () → {Host | e} a): {Host | e} a :=
  Host.begin ()
  let result := body ()
  Host.commit ()
  result

--| A scope written in the request: a line before and a line after.
def logged (name: Text) (body: () → {Host | e} a): {Host | e} a :=
  Host.info "${name}: start"
  let result := body ()
  Host.info "${name}: end"
  result

-- begin, write, [quote], write, commit, with a log line each side: 7 moves
def pay (who: Text) (): {Host} Text := logged who (() =>
  transaction (() =>
    Host.write "${who} order"
    let Ok pence := Host.quote 5 else "${who}: no price"
    Host.write "${who} charged ${pence}"
    "${who} paid ${pence}"))

test "a transaction and a log scope across a park, two requests interleaved" :=
  runIn [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] [pay "ada", pay "grace"]
    == (
      [Some "ada paid 5", Some "grace paid 5"],
      {
        rows = ["grace order", "grace charged 5", "ada order", "ada charged 5"],
        log = ["ada: start", "grace: start", "grace: end", "ada: end"]
      }
    )

-- Ada is parked at her quote and never answered. The scheduler knows about her
-- transaction and rolls it back. Nobody knows about her log scope: "ada: end"
-- is never written, and nothing says so.
test "dropped while parked: the scheduler's scope is closed, the request's own is not" :=
  runIn [0, 0, 0] [pay "ada"]
    == ([None], { rows = [], log = ["ada: start", "dropped while parked: 1 rows rolled back"] })

-- A failure the request handles itself, raised after the park and inside the
-- transaction: the commit is skipped, as is the log's closing line.
def suspicious (who: Text) (): {Host, Throw Text} Text := logged who (() =>
  transaction (() =>
    Host.write "${who} order"
    let Ok pence := Host.quote 5 else throw "no price"
    if pence < 10 then throw "${who}: ${pence} is too cheap to be true" else "${who} paid"))

def payOrThrow (who: Text) (): {Host} Text :=
  handle suspicious who () with
    | return result => result
    | Throw.raise error, _ => error

test "a failure after a park leaves the transaction open; the scheduler closes it at the end" :=
  runIn [0, 0, 0, 0] [payOrThrow "ada"]
    == (
      [Some "ada: 5 is too cheap to be true"],
      { rows = [], log = ["ada: start", "ended inside its transaction: 1 rows rolled back"] }
    )

-- Cancelling by answering with a failure runs the request's own code, which
-- may tidy up, or may carry on as if nothing happened.
def stubborn (): {Host} Text := transaction (() =>
  Host.write "order"
  let _ := Host.quote 5
  Host.write "charged anyway"
  "paid")

def cancelAtQuote (slots: List (Slot a)): List (Slot a) := slots.map (slot =>
  match slot.request with
    | AtQuote _ rest => { slot | request = rest (Err "cancelled") }
    | _ => slot)

test "cancelled with a failure, a request can ignore it and commit" :=
  let (atQuote, world) := moveIn [0, 0] [slot stubborn] World.empty
  finish [0, 0] (cancelAtQuote atQuote) world == ([Some "paid"], { rows = ["order", "charged anyway"], log = [] })

-- The same parked request answered twice: each copy has the transaction and
-- commits it.
test "resumed twice inside a transaction: committed twice" :=
  let (atQuote, world) := moveIn [0, 0, 0] [slot (pay "ada")] World.empty
  finish [0, 0, 0, 0, 1, 1, 1, 1] (atQuote ++ atQuote) world
    == (
      [Some "ada paid 5", Some "ada paid 5"],
      {
        rows = ["ada order", "ada charged 5", "ada order", "ada charged 5"],
        log = ["ada: start", "ada: end", "ada: end"]
      }
    )

-- A handler inside the request whose clause resumes twice, around a park. The
-- request is parked once per branch, one after the other; state inside the
-- handler is per branch, state outside it is shared by the branches.
def bothWays (prog: () → {Choose | e} a): {e} List a :=
  handle prog() with
    | return result => [result]
    | Choose.either (), resume => resume True ++ resume False

def sizes (): {Host} (Nat, List Nat) := State.run 0 (() =>
  bothWays (() =>
    let grams := if Choose.either () then 1 else 100
    let Ok pence := Host.quote grams else 0
    State.modify (asked => asked + 1)
    pence))

test "a clause that resumes twice, with a park in each branch" :=
  (runIn [0] [sizes]).fst == [None] ∧ (runIn [0, 0] [sizes]).fst == [Some (2, [1, 100])]
