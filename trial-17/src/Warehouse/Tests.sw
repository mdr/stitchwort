--| The service's tests, on the model.
namespace Warehouse.Tests

import Std (Bool, Clock, Date, Duration, Fail, Http, Instant, List, Nat, Option, Sql, Text)
import Std.Http (Client, Origin, Request, Unanswered)
import Std.Sql.Way (Kept, Reversed)
import Warehouse.House (..)
import Warehouse.Service (..)
import Warehouse.Worker (..)

--| Two products and two shelves: ten bolts on the first and two on the second.
def house: House := {
  products = [{ id = 1, name = "bolt", least = 0 }, { id = 2, name = "nut", least = 0 }],
  shelves = [{ id = 1, name = "A1", most = 25 }, { id = 2, name = "A2", most = 9 }],
  stock = [{ id = 1, shelf = 1, product = 1, pieces = 10 }, { id = 2, shelf = 2, product = 1, pieces = 2 }],
  receipts = [{ id = 1, product = 1, pieces = 12 }],
  dispatches = [],
  reservations = [],
  shortages = []
}

def noon: Instant := Instant.at (Date.of 2026 12 27) 12 0 0

--| The answers to requests, each at its own time, and the house afterwards.
def servedAt (way: Sql.Way) (requests: List (Instant, Request)): (House, List (Nat, Text)) :=
  Sql.onModel house way (() =>
    requests.map ((now, request) =>
      let response := Clock.fixed now (() => Http.answer respond request)
      (response.status.code, response.body.toText.getOr "")))

--| The same with all of them at noon.
def served (way: Sql.Way) (requests: List Request): (House, List (Nat, Text)) :=
  servedAt way (requests.map (request => (noon, request)))

--| Shelf, product and pieces of each row, in order.
def rows (house: House): List (Nat, Nat, Nat) := (house.stock.map (row => (row.shelf, row.product, row.pieces))).sort

def receive (product shelf pieces: Nat): Request :=
  Http.Test.postText "/receipts" "{\"product\":${product},\"shelf\":${shelf},\"pieces\":${pieces}}"

def move (product from to pieces: Nat): Request :=
  Http.Test.postText "/moves" "{\"product\":${product},\"from\":${from},\"to\":${to},\"pieces\":${pieces}}"

def send (order: Text) (product shelf pieces: Nat): Request :=
  Http.Test.postText "/dispatches"
    "{\"order\":\"${order}\",\"product\":${product},\"shelf\":${shelf},\"pieces\":${pieces}}"

test "receiving adds to a row or makes one; an unknown shelf is refused and nothing is kept" :=
  [Kept, Reversed].all (way =>
    let (after, answers) := served way [receive 1 1 5, receive 2 1 7, receive 1 9 5]
    answers.map .fst == [204, 204, 404] ∧ rows after == [(1, 1, 15), (1, 2, 7), (2, 1, 2)] ∧ after.receipts.length == 3)

test "moving, too much, to the same shelf, and to a shelf that isn't there" := [Kept, Reversed].all (way =>
  let (after, answers) := served way [move 1 1 2 4, move 1 1 2 7, move 1 1 1 3, move 1 1 9 1, move 2 1 2 1]
  answers.map .fst == [204, 409, 204, 404, 409] ∧ rows after == [(1, 1, 6), (2, 1, 6)])

test "sending takes the goods and records the order" :=
  let (after, answers) := served Kept [send "o-1" 1 1 10, send "o-2" 1 1 1]
  answers.map .fst == [204, 409]
    ∧ rows after == [(1, 1, 0), (2, 1, 2)]
    ∧ after.dispatches.map (gone => (gone.order, gone.pieces)) == [("o-1", 10)]

test "the report adds up the shelves, and a product with none has 0" :=
  (served Reversed [Http.Test.get "/stock"]).snd
    == [
      (
        200,
        "{\"products\":[{\"product\":1,\"name\":\"bolt\",\"pieces\":12},{\"product\":2,\"name\":\"nut\",\"pieces\":0}]}"
      )
    ]

test "the report's pages are the whole report" :=
  let many := { house | products = (1 ..= 50).map (id => { id, name = "p${id}", least = 0 }) }
  let pages := report.pages many pageSize 50
  pages.map .length == [20, 20, 10] ∧ pages.concat == report.run many

test "a new product, and its name again" :=
  let new := Http.Test.post "/products" ({ name = "washer", least = 0 }: NewProduct)
  (served Kept [new, new]).snd.map .fst == [201, 409]

test "two moves at once of the same goods: one is refused" :=
  let serve := (request: Request) => () => Clock.fixed noon (() => (Http.answer respond request).status.code)
  (Sql.everyOrder serve house [move 1 1 2 6, move 1 1 2 6]).all (after =>
    (after.answered.map .answer).sort == [204, 409] ∧ rows after.now == [(1, 1, 4), (2, 1, 8)])

test "a shelf takes what it has room for, of all products together, received or moved" :=
  let (after, answers) := served Kept [receive 2 1 16, receive 2 1 15, receive 1 1 1, move 1 1 2 8, move 1 1 2 7]
  answers.map .fst == [409, 204, 409, 409, 204] ∧ rows after == [(1, 1, 3), (1, 2, 15), (2, 1, 9)]

def reserve (order: Text) (product shelf pieces: Nat): Request :=
  Http.Test.postText "/reservations"
    "{\"order\":\"${order}\",\"product\":${product},\"shelf\":${shelf},\"pieces\":${pieces}}"

test "what is reserved is for its order alone" := [Kept, Reversed].all (way =>
  let (after, answers) := served way [
    reserve "ada" 1 1 6,
    reserve "bob" 1 1 5,
    move 1 1 2 5,
    send "bob" 1 1 5,
    send "ada" 1 1 7,
    send "bob" 1 1 3
  ]
  answers.map .fst == [204, 409, 409, 409, 204, 204] ∧ rows after == [(1, 1, 0), (2, 1, 2)])

test "a reservation counts for a day" :=
  let later := (minutes: Nat) => noon.plus (Duration.ofMinutes minutes)
  let asked := (minutes: Nat) =>
    (servedAt Kept [(noon, reserve "ada" 1 1 6), (later minutes, send "bob" 1 1 5)]).snd.map .fst
  asked (24 * 60 - 1) == [204, 409] ∧ asked (24 * 60) == [204, 204]

test "an order and a move at once, each at its own time: the pieces are given once" :=
  let serve := (ask: (Instant, Request)) => () => Clock.fixed ask.fst (() => (Http.answer respond ask.snd).status.code)
  (Sql.everyOrder serve house [(noon, reserve "ada" 1 1 6), (noon.minus (Duration.ofSeconds 5), move 1 1 2 6)]).all
    (after => (after.answered.map .answer).sort == [204, 409])

--| The house with a lowest amount of 10 for bolts, of which it has 12.
def lowBolts: House := { house | products = [{ id = 1, name = "bolt", least = 10 }] }

--| The supplier's answer, copied from its manual.
def taken: Client.Answers := _ _ =>
  Ok (Http.okText "application/json" "{\"id\":\"sup_7\",\"reference\":\"1\",\"eta_days\":3}")

def silent: Client.Answers := _ _ => Err (Unanswered.NoAnswer "nothing in 3 s")

def supplier: Origin := Origin.of "http://supplier.internal"

--| What can happen: a request, or one of the worker's jobs.
type Happening =
  | Asked (request: Request)
  | Noticed
  | Tells (answers: Client.Answers) (shortage: Nat)

def happen (now: Instant) (what: Happening) (): {Sql House} Bool := Clock.fixed now (() =>
  match what with
    | Asked request => (Http.answer respond request).status.code < 400
    | Noticed => (Fail.toResult (() => noticed 1 (Clock.now ()))).isOk
    | Tells answers shortage => (Fail.toResult (() => Client.given answers (() => tell supplier shortage))).isOk)

--| The shortages after these, one after another.
def shortagesAfter (all: List Happening): List (Nat, Standing, Bool) :=
  let (after, _) := Sql.onModel lowBolts Kept (() => all.map (what => happen noon what ()))
  after.shortages.map (row => (row.pieces, row.standing, row.over))

def sends (pieces: Nat): Happening := Asked (send "ada" 1 1 pieces)
def comes (pieces: Nat): Happening := Asked (receive 1 1 pieces)

test "enough of it is no shortage, and too few is one, noticed once" :=
  shortagesAfter [sends 2, Noticed] == [] ∧ shortagesAfter [sends 3, Noticed, Noticed] == [(11, Waiting, False)]

test "it is over when there is enough, and not before; the next is another" :=
  shortagesAfter [sends 5, Noticed, Tells taken 1, comes 2, Noticed] == [(13, Told, False)]
    ∧ (shortagesAfter [sends 5, Noticed, Tells taken 1, comes 3, Noticed]) == [(13, Told, True)]
    ∧ (shortagesAfter [sends 5, Noticed, Tells taken 1, comes 3, sends 1, Noticed]).length == 2

test "no answer: it still waits, and is told of again" :=
  shortagesAfter [sends 3, Noticed, Tells silent 1] == [(11, Waiting, False)]
    ∧ shortagesAfter [sends 3, Noticed, Tells silent 1, Tells taken 1] == [(11, Told, False)]

test "two workers and a request at once: one shortage, in every order" :=
  let short := { lowBolts | stock = [{ id = 1, shelf = 1, product = 1, pieces = 4 }] }
  (Sql.everyOrder (happen noon) short [Noticed, Noticed, sends 1]).all (.now.shortages.length == 1)

test "a lowest amount is set for a product that is there" :=
  let (after, answers) := served Kept [
    Http.Test.putText "/products/1/least" "{\"least\":20}",
    Http.Test.putText "/products/9/least" "{\"least\":20}"
  ]
  answers.map .fst == [204, 404] ∧ after.products.map .least == [20, 0]

--| Monday's house: 20 bolts on the shelves and a lowest amount of 50.
def monday: House := { house |
  products = [{ id = 1, name = "bolt", least = 50 }],
  stock = [{ id = 1, shelf = 1, product = 1, pieces = 20 }]
}

def lowered (least: Nat): Happening := Asked (Http.Test.putText "/products/1/least" "{\"least\":${least}}")

--| Monday's shortages after these.
def mondayAfter (all: List Happening): List (Nat, Standing, Bool) :=
  let (after, _) := Sql.onModel monday Kept (() => all.map (what => happen noon what ()))
  after.shortages.map (row => (row.pieces, row.standing, row.over))

test "with a lowest amount that is met, the supplier is not told any more" :=
  mondayAfter [Noticed, lowered 10, Tells taken 1] == [(80, Waiting, True)]

test "one that the supplier was told of goes on until the goods come, so no second is ordered" :=
  mondayAfter [Noticed, Tells taken 1, lowered 10, sends 15, Noticed] == [(80, Told, False)]

test "with a lowest amount that isn't met, the shortage goes on" :=
  mondayAfter [Noticed, lowered 21, Tells taken 1] == [(80, Told, False)]
