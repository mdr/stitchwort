--| The service on the model of its database, with its own client and a pretend catalogue.
namespace Lending.Tests
import Lending.Api (..)
import Lending.Api (Api)
import Lending.Catalogue (isbnOf)
import Lending.Model (..)
import Lending.Service (respond)
import Std (Clock, Date, Fail, Http, Instant, Nat, Option, Result, Sql, Text)
import Std.Http (Client, Origin, Problem, Request, Response, Status)
import Std.Http.Problem (Refused)
import Std.Sql.Way (Kept)

def day: Date := Date.of 2027 1 4
def morning: Instant := Instant.at day 9 0 0
def later (days: Int): Instant := Instant.at (day.addDays days) 9 0 0

def person (id: Nat) (name: Text): Member := { id, name, staff = False }

def loan (id copy member: Nat) (due: Date): Loan :=
  { id, request = "r${id}", copy, member, due, renewals = 0, returned = None }

--| Ada has five loans, Bob has the one copy of "Emma", and a copy of "Persuasion" is free.
def library: Library := {
  members = [person 1 "Ada", person 2 "Bob", person 3 "Cy", { id = 4, name = "Di", staff = True }],
  books = [
    { id = 10, isbn = "9780141439587", title = "Emma", authors = "Jane Austen" },
    { id = 11, isbn = "9780141439686", title = "Persuasion", authors = "Jane Austen" },
    { id = 12, isbn = "9780141439600", title = "A Tale of Two Cities", authors = "Charles Dickens" }
  ],
  copies = [{ id = 100, book = 10 }, { id = 110, book = 11 }, ..(1 ..= 5).map (n => { id = 120 + n, book = 12 })],
  loans = [
    loan (id := 20) (copy := 100) (member := 2) (Date.of 2027 1 10),
    ..(1 ..= 5).map (n => loan n (120 + n) 1 ((Date.of 2027 1 2).addDays n.toInt))
  ],
  reservations = []
}

def catalogueAt: Origin := Origin.of "http://catalogue.internal"
def desk: Origin := Origin.of "http://lending.internal"

--| The catalogue's answers, as its manual shows them.
def catalogue (request: Request): Response := match request.path with
  | ["isbn", "9780306406157"] =>
    Http.okText "application/json" "{\"title\":\"Shells\",\"authors\":[\"E. Mussel\",\"O. Whelk\"]}"
  | ["isbn", "9781861972712"] => Http.okText "application/json" "{\"title\":\"Anon\"}"
  | ["isbn", "9783161484100"] => Http.okText "text/html" "<html>busy</html>"
  | ["isbn", "9780140449136"] => Response.empty Status.serviceUnavailable
  | _ => Response.empty Status.notFound

--| Runs `calls` against the service, begun in `start`: the library afterwards, and what they gave.
def atDesk (start: Library) (now: Instant) (calls: () → {Client, Fail} a): {Fail} (Library, a) :=
  let (after, result) := Sql.onModel start Kept (() =>
    Clock.fixed now (() =>
      Fail.toResult (() =>
        Client.answeredBy
          (request => Client.answeredBy catalogue (() => Http.answer (respond catalogueAt) request))
          calls)))
  (after, result.orFail)

--| The refusal's code, for a call that was refused as the API says.
def codeOf (answer: Result (Result a Refusal) Problem): Option Reason := match answer with
  | Ok (Err refusal) => Some refusal.code
  | _ => None

--| The status of a refusal that the API doesn't describe.
def statusOf (answer: Result a Problem): Option Nat := match answer with
  | Err (Refused response _) => Some response.status.code
  | _ => None

test "a free copy is lent for 21 days" :=
  let (after, answer) := atDesk library morning (() => Api.borrow.call desk { request = "x", member = 3, book = 11 })
  answer.toOption.flatMap .toOption |> .map (view => (view.copy, view.due, view.renewals))
    == Some (110, Date.of 2027 1 25, 0)
    ∧ (outTo 3).run after |> .map .copy == [110]

test "a sixth loan is refused, and an unknown member or book is a 404" :=
  let borrow := (member book: Nat) =>
    (atDesk library morning (() => Api.borrow.call desk { request = "x", member, book })).snd
  codeOf (borrow 1 11) == Some TooManyLoans ∧ statusOf (borrow 9 11) == Some 404 ∧ statusOf (borrow 3 99) == Some 404

test "a request sent twice is one loan; the same key from another member is refused" :=
  let borrow := (member: Nat) => Api.borrow.call desk { request = "x", member, book = 11 }
  let (after, (first, second, other)) := atDesk library morning (() => (borrow 3, borrow 3, borrow 4))
  first == second ∧ first.isOk ∧ codeOf other == Some RequestUsed ∧ after.loans.length == 7

test "reserved books go to the first who asked, and nobody else gets the copy meanwhile" :=
  let borrow := (request: Text) (member: Nat) => Api.borrow.call desk { request, member, book = 10 }
  let (after, (renewal, back, di, cy)) := atDesk library morning (() =>
    let _ := Api.reserve.call desk { member = 3, book = 10 }
    let _ := Api.reserve.call desk { member = 4, book = 10 }
    let renewal := Api.renew.call desk (20, { renewal = 1 })
    let back := Api.giveBack.call desk 20
    (renewal, back, borrow "di" 4, borrow "cy" 3))
  codeOf renewal == Some ReservedByAnother
    ∧ back.toOption == Some (Ok { copy = 100, keptFor = Some 3 })
    ∧ codeOf di == Some NoCopyFree
    ∧ cy.toOption.flatMap .toOption |> .map .copy == Some 100
    ∧ after.reservations.map .member == [4]

test "a free copy can't be reserved, nor a book twice" :=
  let (_, answers) :=
    atDesk library morning (() => [11, 10, 10].map (book => codeOf (Api.reserve.call desk { member = 3, book })))
  answers == [Some CopyFree, None, Some AlreadyReserved]

test "two renewals, each from the day it is asked, and one sent twice counts once" :=
  let renew := (renewal: Nat) => Api.renew.call desk (20, { renewal })
  let (_, answers) := atDesk library (later 2) (() => [1, 1, 3, 2, 3].map (n => (renew n, codeOf (renew n))))
  answers.map .snd == [None, None, Some NotTheNextRenewal, None, Some RenewedTwice]
    ∧ answers.filterMap (.fst.toOption) |> .filterMap .toOption |> .map (view => (view.renewals, view.due))
      == [1, 1, 2].map (n => (n, Date.of 2027 1 27))

test "a copy comes back once, and is free then" :=
  let (after, (first, second)) := atDesk library morning (() => (Api.giveBack.call desk 20, Api.giveBack.call desk 20))
  first.toOption == Some (Ok { copy = 100, keptFor = None })
    ∧ codeOf second == Some AlreadyReturned
    ∧ (free 10).run after |> .map .id == [100]

test "what is overdue, with the member's name, and a day that isn't one" :=
  let (_, answer) := atDesk library morning (() => Api.overdue.call desk (Some (Date.of 2027 1 5)))
  answer.toOption.map (.map (row => (row.loan, row.name))) == Some [(1, "Ada"), (2, "Ada")]
    ∧ (raw (Http.Test.get "/overdue?on=tuesday")).fst == 400

test "books by title, a page at a time" :=
  let many :=
    { library | books = (1 ..= 45).map (n => { id = n, isbn = "i${n}", title = "Vol ${100 + n}", authors = "" }) }
  let page := (after: Option Text) => Api.search.callOrFail desk { title = Some "vol", page = after }
  let (_, pages) := atDesk many morning (() =>
    let first := page None
    let second := page first.next
    let third := page second.next
    [first, second, third])
  pages.map .books.length == [20, 20, 5]
    ∧ pages.flatMap .books |> .map .id == (1 ..= 45)
    ∧ pages.map .next.isSome == [True, True, False]

test "a new book, from what the catalogue says" :=
  let add := (isbn: Text) => Api.add.call desk { isbn, copies = 2 }
  let (after, (shells, again, anon)) :=
    atDesk library morning (() => (add "978-0-306-40615-7", add "9780306406157", add "9781861972712"))
  shells.toOption.flatMap .toOption |> .map .authors == Some "E. Mussel, O. Whelk"
    ∧ codeOf again == Some BookKnown
    ∧ anon.toOption.flatMap .toOption |> .map .authors == Some ""
    ∧ after.copies.length == library.copies.length + 4

test "the catalogue has no such book, sends rubbish, or is down; and a mistyped ISBN isn't asked for" :=
  ["9780470059029", "9783161484100", "9780140449136", "9780306406158"].map (isbn =>
    let (after, answer) := atDesk library morning (() => Api.add.call desk { isbn, copies = 1 })
    (statusOf answer, after.books.length))
    == [(Some 422, 3), (Some 502, 3), (Some 503, 3), (Some 422, 3)]

--| The status and the body for a request as it stands.
def raw (request: Request): (Nat, Text) :=
  (Sql.onModel library { reversed = False, numbers = [21] } (() =>
    Clock.fixed morning (() =>
      let answer := Client.answeredBy catalogue (() => Http.answer (respond catalogueAt) request)
      (answer.status.code, answer.body.toText.getOr "")))).snd

test "the JSON as the API's page shows it" :=
  raw (Http.Test.postText "/loans" "{\"request_id\":\"x\",\"member_id\":3,\"book_id\":11}")
    == (201, "{\"loan_id\":21,\"copy_id\":110,\"member_id\":3,\"due\":\"2027-01-25\",\"renewals\":0}")
    ∧ raw (Http.Test.postText "/loans" "{\"request_id\":\"x\",\"member_id\":1,\"book_id\":11}")
      == (409, "{\"code\":\"too_many_loans\",\"message\":\"a member may have 5 loans at a time\"}")
    ∧ (raw (Http.Test.postText "/loans" "{\"request_id\":\"x\",\"member\":3,\"book_id\":11}")).fst == 400
    ∧ (raw (Http.Test.get "/members/3/loans")) == (200, "[]")

--| What the service does for one request, its catalogue never asked.
def serve (request: Request): () → {Sql Library} Nat := () =>
  Clock.fixed morning (() =>
    Client.failing (Std.Http.Unanswered.NotSent "no network") (() =>
      (Http.answer (respond catalogueAt) request).status.code))

def borrowing (request: Text) (member: Nat): {Fail} Request :=
  Http.Test.postText "/loans" "{\"request_id\":\"${request}\",\"member_id\":${member},\"book_id\":11}"

test "two members want the last copy at once: one has it, in every order" :=
  (Sql.everyOrder serve library [borrowing "a" 3, borrowing "b" 4]).all (after =>
    (after.answered.map .answer).sort == [201, 409] ∧ (outOf 110).run after.now |> .length == 1)

test "a member with four loans asks for two more at once: one is refused, in every order" :=
  let start :=
    { library | copies = [{ id = 111, book = 11 }, ..library.copies], loans = library.loans.filter (.id != 5) }
  (Sql.everyOrder serve start [borrowing "a" 1, borrowing "b" 1]).all (after =>
    (after.answered.map .answer).sort == [201, 409] ∧ (outTo 1).run after.now |> .length == 5)

test "a member of staff with nine loans gets a tenth and no eleventh" :=
  let start := { library |
    copies = [..library.copies, ..(200 ..= 210).map (n => { id = n, book = 11 })],
    loans = (1 ..= 9).map (n => loan (30 + n) (200 + n) 4 morning.date)
  }
  let (after, codes) := atDesk start morning (() =>
    let borrow := request => Api.borrow.call desk { request, member = 4, book = 11 }
    (borrow "x", borrow "y"))
  codeOf codes.fst == None ∧ codeOf codes.snd == Some TooManyLoans ∧ (outTo 4).run after |> .length == 10

test "one request twice at the same moment is one loan" :=
  (Sql.everyOrder serve library [borrowing "a" 3, borrowing "a" 3]).all (after =>
    after.answered.map .answer == [201, 201] ∧ after.now.loans.length == 7)

test "an ISBN with and without hyphens, and with a wrong digit" :=
  ["978-0-306-40615-7", "9780306406157", "9780306406158", "x"].map isbnOf
    == [Some "9780306406157", Some "9780306406157", None, None]
