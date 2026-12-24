namespace Village

import Std (Http, Sql)
import Std.Http (Request)
import Std.Http.Method (Post)
import Std.Sql.Way (Kept, Reversed)

--| Two books, two readers, and one loan of book 1 to ada, lent on day
--| 100 and so due on day 121.
def shelf: Library := {
  books = [{ id = 1, title = "Kidnapped" }, { id = 2, title = "Middlemarch" }, { id = 3, title = "Emma" }],
  readers = [{ id = 1, name = "ada" }, { id = 2, name = "grace" }],
  loans = [{ id = 1, book = 1, reader = 1, lent = 100, due = 121, returned = None }]
}

--| The library after the requests, each made on the day `day`, and the
--| status and body of each answer, with the model answering `way` round.
def served (start: Library) (way: Sql.Way) (day: Nat) (requests: List Request): (Library, List (Nat, Text)) :=
  Sql.onModel start way (() =>
    requests.map (request =>
      let response := Http.answer (respond day) request
      (response.status.code, response.body.toText.getOr "")))

--| What both ways of running the model answer, when they agree.
def bothWays (start: Library) (day: Nat) (requests: List Request): Option (Library, List (Nat, Text)) :=
  let kept := served start Kept day requests
  if kept == served start Reversed day requests then Some kept else None

def lendTo (book reader: Nat): Request := Http.Test.postText "/loans" "{\"book\":${book},\"reader\":${reader}}"

def giveBack1: Request := Http.Test.request Post "/loans/1/return" "".utf8

def giveBack7: Request := Http.Test.request Post "/loans/7/return" "".utf8

test "a reader is registered with the next number" :=
  (bothWays shelf 130 [Http.Test.post "/readers" ({ name = "mary" }: NewReader)]).map (after =>
    (after.fst.readers.length, after.snd))
    == Some (3, [(201, "{\"id\":3}")])

test "a book on the shelf is lent for three weeks" :=
  (bothWays shelf 130 [lendTo (book := 2) (reader := 2)]).map (after => (after.fst.loans.get 0, after.snd))
    == Some (Some { id = 2, book = 2, reader = 2, lent = 130, due = 151, returned = None }, [(201, "{\"id\":2}")])

test "a book that is out is not lent, nor one the library hasn't, nor to a stranger" :=
  (bothWays shelf 130 [
    lendTo (book := 1) (reader := 2),
    lendTo (book := 9) (reader := 2),
    lendTo (book := 2) (reader := 9)
  ]).map
    (after => (after.fst == shelf, after.snd.map .fst))
    == Some (True, [409, 404, 404])

test "a book given back can be lent again, and the old loan is still there" :=
  (bothWays shelf 130 [giveBack1, lendTo (book := 1) (reader := 2), giveBack1, giveBack7]).map (after =>
    (after.fst.loans.map (loan => (loan.id, loan.returned)), after.snd.map .fst))
    == Some ([(2, None), (1, Some 130)], [200, 201, 404, 404])

test "what a reader has out" :=
  (bothWays shelf 130 [
    lendTo (book := 2) (reader := 1),
    Http.Test.get "/readers/1/loans",
    Http.Test.get "/readers/2/loans"
  ]).map
    (.snd.drop 1)
    == Some [(200, "[{\"loan\":1,\"book\":1,\"due\":121},{\"loan\":2,\"book\":2,\"due\":151}]"), (200, "[]")]

test "the overdue list: open loans past their day, oldest first, with names" :=
  let start := { shelf |
    loans = [
      { id = 3, book = 3, reader = 2, lent = 90, due = 111, returned = Some 120 },
      { id = 2, book = 2, reader = 2, lent = 95, due = 116, returned = None },
      ..shelf.loans
    ]
  }
  [121, 122].map (day => (bothWays start day [Http.Test.get "/overdue"]).map .snd)
    == [
      Some [(200, "[{\"loan\":2,\"book\":2,\"reader\":\"grace\",\"due\":116}]")],
      Some [
        (
          200,
          "[{\"loan\":2,\"book\":2,\"reader\":\"grace\",\"due\":116},{\"loan\":1,\"book\":1,\"reader\":\"ada\",\"due\":121}]"
        )
      ]
    ]
