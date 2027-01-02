--| What the service and its callers say to each other. The service makes its routes from these, and a client its calls.
namespace Lending.Api
import Std (Date, List, Nat, Option, Result, Text)
import Std.Http (Endpoint, Hole, Path, Status)
import Std.Http.Method (Get, Post)

--| Why a request that reads is refused all the same.
@[json, json.names "snake_case"]
type Reason =
  | TooManyLoans
  | NoCopyFree
  | RequestUsed
  | AlreadyReturned
  | RenewedTwice
  | ReservedByAnother
  | NotTheNextRenewal
  | CopyFree
  | AlreadyReserved
  | BookKnown

@[json]
type Refusal = { code: Reason, message: Text }

--| `request` is a text of the caller's own, new for each loan. The same request sent again is answered with the same loan.
@[json]
type Borrowing = {
  @[json.name "request_id"] request: Text,
  @[json.name "member_id", json.digits] member: Nat,
  @[json.name "book_id", json.digits] book: Nat
}

@[json]
type LoanView = {
  @[json.name "loan_id", json.digits] id: Nat,
  @[json.name "copy_id", json.digits] copy: Nat,
  @[json.name "member_id", json.digits] member: Nat,
  due: Date,
  @[json.digits] renewals: Nat
}

--| Which renewal is asked for: 1 or 2. Asked for again, it is answered as before and changes nothing.
@[json]
type Renewing = { @[json.digits] renewal: Nat }

@[json]
type Returned = {
  @[json.name "copy_id", json.digits] copy: Nat,
  @[json.name "kept_for_member_id", json.digits] keptFor: Option Nat
}

@[json]
type Reserving = {
  @[json.name "member_id", json.digits] member: Nat,
  @[json.name "book_id", json.digits] book: Nat
}

@[json]
type ReservationView = { @[json.name "reservation_id", json.digits] id: Nat }

@[json]
type BookView = {
  @[json.name "book_id", json.digits] id: Nat,
  isbn: Text,
  title: Text,
  authors: Text
}

@[json]
type BooksPage = {
  books: List BookView,
  @[json.name "next_page"] next: Option Text
}

type Search = { title: Option Text, page: Option Text }

@[json]
type OverdueView = {
  @[json.name "loan_id", json.digits] loan: Nat,
  @[json.name "member_id", json.digits] member: Nat,
  @[json.name "member_name"] name: Text,
  due: Date
}

@[json]
type NewBook = { isbn: Text, @[json.digits] copies: Nat }

def Paths.loan: Path Nat := Path.from "loans" |> .hole (Hole.nat "id")

def Paths.search: Path Search :=
  Path.of (title page => { title, page })
    |> .at "books"
    |> .query .title (Hole.text "title")
    |> .query .page (Hole.text "page")
    |> .path

def Api.borrow: Endpoint Borrowing (Result LoanView Refusal) :=
  Endpoint.on Post (Path.from "loans" |> .body Borrowing) LoanView (status := Status.created)
    |> .refusing Status.conflict Refusal

def Api.renew: Endpoint (Nat, Renewing) (Result LoanView Refusal) :=
  Endpoint.on Post (Paths.loan |> .at "renew" |> .body Renewing) LoanView |> .refusing Status.conflict Refusal

def Api.giveBack: Endpoint Nat (Result Returned Refusal) :=
  Endpoint.on Post (Paths.loan |> .at "return") Returned |> .refusing Status.conflict Refusal

def Api.ofMember: Endpoint Nat (List LoanView) :=
  Endpoint.on Get (Path.from "members" |> .hole (Hole.nat "id") |> .at "loans") (List LoanView)

def Api.overdue: Endpoint (Option Date) (List OverdueView) :=
  Endpoint.on Get (Path.from "overdue" |> .query (Hole.date "on")) (List OverdueView)

def Api.reserve: Endpoint Reserving (Result ReservationView Refusal) :=
  Endpoint.on Post (Path.from "reservations" |> .body Reserving) ReservationView (status := Status.created)
    |> .refusing Status.conflict Refusal

def Api.search: Endpoint Search BooksPage := Endpoint.on Get Paths.search BooksPage

def Api.add: Endpoint NewBook (Result BookView Refusal) :=
  Endpoint.on Post (Path.from "books" |> .body NewBook) BookView (status := Status.created)
    |> .refusing Status.conflict Refusal
