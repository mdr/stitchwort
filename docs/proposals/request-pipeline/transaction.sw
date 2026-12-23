-- A layer that comes later, a transaction for each request, over a fake
-- table: the same two handlers in both orders, and the wrong order keeps half
-- a booking. Checks and runs today.
namespace Booked

import Std (Empty, List, Nat, State)

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

type Response = { status: Nat }

type Table = { parcels: List Nat }

--| The database as the runner holds it: what is committed.
ability Store where
  read: () → {Store} Table
  commit: Table → {Store} ()

--| Books a parcel: writes the row, then asks for a price, which is refused
--| over 30 kg.
def book (grams: Nat): {State Table, Throw Response} Response :=
  State.modify (table => { parcels = table.parcels ++ [grams] })
  if grams > 30000 then throw { status = 422 } else { status = 201 }

--| An error the code threw on purpose becomes its answer.
def errorsToAnswers (prog: () → {Throw Response | e} Response): {e} Response :=
  handle prog() with
    | return response => response
    | Throw.raise error, _ => error

--| One transaction: the work inside sees its own copy of the table, which
--| is committed when the work returns. Work that leaves any other way (a
--| thrown error, a failure, being dropped at a time limit) never reaches
--| the commit.
def transaction (prog: () → {State Table | e} a): {Store | e} a :=
  let (after, result) := State.run (Store.read ()) prog
  Store.commit after
  result

--| Right: the transaction is inside the error mapping, so a thrown error
--| leaves through it and nothing is committed.
def answer (grams: Nat): {Store} Response := errorsToAnswers (() => transaction (() => book grams))

--| Wrong: by the time the transaction sees the refusal it is an ordinary
--| answer, so the half-made booking is committed.
def answerWrong (grams: Nat): {Store} Response := transaction (() => errorsToAnswers (() => book grams))

def storeInMemory (prog: () → {Store, State Table | e} a): {State Table | e} a :=
  handle prog() with
    | return result => result
    | Store.read _, resume => resume (State.get ())
    | Store.commit table, resume =>
      State.put table
      resume ()

def rowsAfter (wrapping: Nat → {Store} Response) (grams: List Nat): (List Nat, List Nat) :=
  let (table, responses) :=
    State.run { parcels = [] } (() => grams.map (weight => storeInMemory (() => wrapping weight)))
  (responses.map .status, table.parcels)

test "a refused booking leaves no row" := rowsAfter answer [1200, 50000] == ([201, 422], [1200])

test "wrong order 3: transaction outside the error mapping commits the refused booking's row" :=
  rowsAfter answerWrong [1200, 50000] == ([201, 422], [1200, 50000])
