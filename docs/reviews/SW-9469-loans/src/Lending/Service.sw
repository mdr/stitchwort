--| The handlers and the routes.
namespace Lending.Service
import Lending.Api (..)
import Lending.Api (Api)
import Lending.Catalogue (looked, isbnOf, Answer, Found, Unknown, Down, Rubbish)
import Lending.Model (..)
import Std (Clock, Date, Fail, Http, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Client, Origin, Request, Response, Route, Status)
import Std.Sql.Clash (CantHold, Taken)

--| How many loans the member may have at a time.
def Member.mostLoans (member: Member): Nat := if member.staff then 10 else 5
def loanDays: Int := 21
def mostRenewals: Nat := 2
def pageSize: Nat := 20
def mostCopies: Nat := 50

def refusal (code: Reason) (message: Text): Result a Refusal := Err { code, message }

def notFound (what: Text): {Throw ApiError} a := Http.refuse Status.notFound "not_found" "there is no such ${what}"

--| Saves what nothing can be in the way of. A clash is a mistake of ours: a 500, with the reason in the log.
def written (write: Sql.Write Library): {Sql Library, Fail} () := match write.save with
  | Ok _ => ()
  | Err clash => Fail.fail "a write was refused: ${clash}"

def Loan.view (loan: Loan): LoanView :=
  { id = loan.id, copy = loan.copy, member = loan.member, due = loan.due, renewals = loan.renewals }

def today (): {Clock} Date := (Clock.now ()).date

-- Borrowing.

--| A copy that the member may take, and the reservation that it was kept under, if any.
type Choice = { copy: Nat, under: Option Nat }

--| The copy that is kept for the member, or else one that is free.
def chosen (asked: Borrowing): {Sql Library, Fail} Option Choice :=
  match (keptFor asked.member asked.book).first.fetch with
    | Some reservation => reservation.copy.map (copy => { copy, under = Some reservation.id })
    | None => (free asked.book).first.fetch.map (copy => { copy = copy.id, under = None })

--| Lends the copy, unless somebody has it. A reservation that it was kept under is over.
def lent (asked: Borrowing) (day: Date) (choice: Choice): {Sql Library, Fail, Throw ApiError} Result LoanView Refusal :=
  if (outOf choice.copy).any.fetch then refusal NoCopyFree "every copy of that book is out or kept"
  else
    let due := day.addDays loanDays
    match (lend asked.request choice.copy asked.member due).save with
      | Err (CantHold _ _ _) =>
        Http.refuse Status.unprocessable "bad_request_id" "request_id: a text with no U+0000 in it"
      | Err clash => Fail.fail "the loan was refused: ${clash}"
      | Ok id =>
        match choice.under with
          | Some reservation => written (collected reservation)
          | None => ()
        Ok { id, copy = choice.copy, member = asked.member, due, renewals = 0 }

def borrowed (day: Date) (asked: Borrowing): {Sql Library, Fail, Throw ApiError} Result LoanView Refusal :=
  Sql.transaction (busy := Http.busy) (() =>
    match (loanByRequest asked.request).first.fetch with
      | Some loan =>
        if loan.member == asked.member then Ok loan.view
        else refusal RequestUsed "that request_id was used for another loan"
      | None =>
        let Some borrower := (memberById asked.member).first.fetch else notFound "member"
        if !(bookById asked.book).any.fetch then notFound "book"
        if (outTo asked.member).total Sql.count |> .fetch ≥ borrower.mostLoans then
          refusal TooManyLoans "a member may have ${borrower.mostLoans} loans at a time"
        else
          match chosen asked with
            | None => refusal NoCopyFree "every copy of that book is out or kept"
            | Some choice => lent asked day choice)

-- Renewing.

def renewed (day: Date) (id: Nat) (asked: Renewing): {Sql Library, Fail, Throw ApiError} Result LoanView Refusal :=
  Sql.transaction (busy := Http.busy) (() =>
    let Some loan := (loanById id).first.fetch else notFound "loan"
    let Some copy := (copyById loan.copy).first.fetch else notFound "copy"
    if loan.returned.isSome then refusal AlreadyReturned "that copy has come back"
    else if loan.renewals == asked.renewal ∧ asked.renewal > 0 then Ok loan.view
    else if loan.renewals ≥ mostRenewals then refusal RenewedTwice "a loan is renewed ${mostRenewals} times at most"
    else if asked.renewal != loan.renewals + 1 then
      refusal NotTheNextRenewal "the next renewal of that loan is number ${loan.renewals + 1}"
    else if (queue copy.book).first.fetch.isSome then refusal ReservedByAnother "somebody waits for that book"
    else
      let due := day.addDays loanDays
      written (extend id due asked.renewal)
      Ok ({ loan | due, renewals = asked.renewal }: Loan).view)

-- Returning.

--| Keeps the copy for the first member who waits for the book: who that is, if somebody does.
def passedOn (copy: Copy): {Sql Library, Fail} Option Nat := match (queue copy.book).first.fetch with
  | None => None
  | Some next =>
    written (keep next.id copy.id)
    Some next.member

def returned (day: Date) (id: Nat): {Sql Library, Fail, Throw ApiError} Result Returned Refusal :=
  Sql.transaction (busy := Http.busy) (() =>
    let Some loan := (loanById id).first.fetch else notFound "loan"
    let Some copy := (copyById loan.copy).first.fetch else notFound "copy"
    if loan.returned.isSome then refusal AlreadyReturned "that copy has come back"
    else
      written (giveBack id day)
      Ok { copy = copy.id, keptFor = passedOn copy })

-- Reserving.

def reserved (asked: Reserving): {Sql Library, Fail, Throw ApiError} Result ReservationView Refusal :=
  Sql.transaction (busy := Http.busy) (() =>
    if !(memberById asked.member).any.fetch then notFound "member"
    if !(bookById asked.book).any.fetch then notFound "book"
    if (free asked.book).first.fetch.isSome then refusal CopyFree "a copy of that book is free: borrow it"
    else
      match (reserve asked.book asked.member).save with
        | Ok id => Ok { id }
        | Err (Taken _) => refusal AlreadyReserved "that member has reserved that book"
        | Err clash => Fail.fail "the reservation was refused: ${clash}")

-- Looking.

def loansOf (member: Nat): {Sql Library, Fail, Throw ApiError} List LoanView :=
  Sql.transaction (busy := Http.busy) (() =>
    if !(memberById member).any.fetch then notFound "member"
    ((outTo member).orderBy .due |> .thenBy (Sql.ascending .id)).fetch.map .view)

def overdueOn (day: Date): {Sql Library, Fail} List OverdueView := (overdue day).fetch.map (row =>
  { loan = row.left.id, member = row.right.id, name = row.right.name, due = row.left.due })

def Book.view (book: Book): BookView := { id = book.id, isbn = book.isbn, title = book.title, authors = book.authors }

def found (search: Search): {Sql Library, Fail, Throw ApiError} BooksPage :=
  let books := titled search.title
  let Some rest := books.afterGiven search.page
    else Http.refuse Status.badRequest "bad_page" "page: not a place in this list"
  let rows := (rest.limit (pageSize + 1)).fetch
  let page := rows.take pageSize
  let next := match page.last with
    | Some last if rows.length > pageSize => Some (books.cursor last)
    | _ => None
  { books = page.map .view, next }

-- A new book.

--| Saves the book with its copies, both or neither.
def stocked (isbn title authors: Text) (copies: Nat): {Sql Library, Fail, Throw ApiError} Result BookView Refusal :=
  Sql.transaction (busy := Http.busy) (() =>
    match (addBook isbn title authors).save with
      | Err (Taken _) => refusal BookKnown "that book is in the library's list"
      | Err clash => Http.refuse Status.badGateway "bad_catalogue" "the catalogue's answer can't be used"
      | Ok id =>
        (1 ..= copies).forEach (_ =>
          match (addCopy id).save with
            | Ok _ => ()
            | Err clash => Fail.fail "a copy was refused: ${clash}")
        Ok { id, isbn, title, authors })

--| What the service makes of the catalogue's answer. Nothing is saved without one: a 503 says to ask again.
def catalogued (isbn: Text) (copies: Nat) (answer: Answer):
    {Sql Library, Fail, Throw ApiError} Result BookView Refusal :=
  match answer with
    | Found title authors => stocked isbn title authors copies
    | Unknown => Http.refuse Status.unprocessable "unknown_isbn" "the catalogue has no book of that ISBN"
    | Down why => Throw.throw (away Status.serviceUnavailable "the catalogue doesn't answer just now" why)
    | Rubbish why => Throw.throw (away Status.badGateway "the catalogue's answer can't be used" why)

--| An error about the catalogue: the caller is told what, and the log why.
def away (status: Status) (message reason: Text): ApiError :=
  { status, code = "no_catalogue", message, details = Std.Json.JNull, reason = Some reason }

--| The ISBN to ask the catalogue for, where the library may add the book.
def wanted (new: NewBook): {Sql Library, Fail, Throw ApiError} Result Text Refusal :=
  let Some isbn := isbnOf new.isbn
    else Http.refuse Status.unprocessable "bad_isbn" "isbn: expected an ISBN of 13 digits"
  if new.copies == 0 ∨ new.copies > mostCopies then
    Http.refuse Status.unprocessable "bad_copies" "copies: expected 1 to ${mostCopies}"
  if (bookByIsbn isbn).any.fetch then refusal BookKnown "that book is in the library's list" else Ok isbn

--| Asks the catalogue, then saves what it said.
def ordered (catalogue: Origin) (isbn: Text) (copies: Nat):
    {Client, Sql Library, Fail, Throw ApiError} Result BookView Refusal :=
  catalogued isbn copies (looked catalogue isbn)

def orderedIf (catalogue: Origin) (copies: Nat) (wanted: Result Text Refusal):
    {Client, Sql Library, Fail, Throw ApiError} Result BookView Refusal :=
  match wanted with
    | Err refused => Err refused
    | Ok isbn => ordered catalogue isbn copies

@[allow "split-transaction", allow "unused-ability"] -- a call can't be in a transaction, and the database refuses an ISBN it has
def added (catalogue: Origin) (new: NewBook):
    {Client, Clock, Sql Library, Fail, Throw ApiError} Result BookView Refusal :=
  orderedIf catalogue new.copies (wanted new)

-- The handlers that go by the day it is.

def borrowedToday (asked: Borrowing): {Clock, Sql Library, Fail, Throw ApiError} Result LoanView Refusal :=
  borrowed (today ()) asked

def renewedToday (id: Nat) (asked: Renewing): {Clock, Sql Library, Fail, Throw ApiError} Result LoanView Refusal :=
  renewed (today ()) id asked

def returnedToday (id: Nat): {Clock, Sql Library, Fail, Throw ApiError} Result Returned Refusal :=
  returned (today ()) id

def respond (catalogue: Origin) (request: Request): {Client, Clock, Sql Library, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.serving Api.borrow borrowedToday,
      Route.serving Api.renew ((id, asked) => renewedToday id asked),
      Route.serving Api.giveBack returnedToday,
      Route.serving Api.reserve reserved,
      Route.serving Api.ofMember loansOf,
      Route.serving Api.search found,
      Route.serving Api.overdue (on => overdueOn (on.getOr (today ()))),
      Route.serving Api.add (added catalogue)
    ]
    request
