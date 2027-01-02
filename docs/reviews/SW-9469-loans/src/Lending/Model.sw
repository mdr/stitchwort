--| What the lending library knows: its tables, the questions asked of them and the changes made to them.
namespace Lending.Model
import Std (Date, List, Nat, Option, Sql, Text)

@[sql]
type Member = { id: Nat, name: Text, staff: Bool }

--| `isbn` is thirteen digits. `authors` is as it is printed, and empty where the catalogue named nobody.
@[sql]
type Book = { id: Nat, isbn: Text, title: Text, authors: Text }

@[sql]
type Copy = { id: Nat, book: Nat }

--| A copy lent to a member. It stays when the copy comes back: `returned` is `None` while it is out.
--| `request` is the caller's own key for the loan, so that a request sent twice makes one loan.
@[sql]
type Loan = {
  id: Nat,
  request: Text,
  copy: Nat,
  member: Nat,
  due: Date,
  renewals: Nat,
  returned: Option Date
}

--| A member's place in the queue for a book, in the order of `id`. `copy` is the one kept for them, once there is one.
@[sql]
type Reservation = { id: Nat, book: Nat, member: Nat, copy: Option Nat }

type Library = {
  members: List Member,
  books: List Book,
  copies: List Copy,
  loans: List Loan,
  reservations: List Reservation
}

def Library.copyOf: Sql.Link Library Copy Book := Sql.link .copies .book (to := .books) (key := .id)
def Library.loanOf: Sql.Link Library Loan Copy := Sql.link .loans .copy (to := .copies) (key := .id)
def Library.loanTo: Sql.Link Library Loan Member := Sql.link .loans .member (to := .members) (key := .id)
def Library.reservationOf: Sql.Link Library Reservation Book := Sql.link .reservations .book (to := .books) (key := .id)
def Library.reservationBy: Sql.Link Library Reservation Member :=
  Sql.link .reservations .member (to := .members) (key := .id)
def Library.keptAs: Sql.Link Library Reservation Copy := Sql.link .reservations .copy (to := .copies) (key := .id)

def Members.table: Sql.Table Library Member :=
  Sql.table .members (key := .id)
    |> .withMade .id
    |> .referredToBy Library.loanTo
    |> .referredToBy Library.reservationBy

def Books.table: Sql.Table Library Book :=
  Sql.table .books (key := .id)
    |> .withMade .id
    |> .withUnique .isbn
    |> .referredToBy Library.copyOf
    |> .referredToBy Library.reservationOf

def Copies.table: Sql.Table Library Copy :=
  Sql.table .copies (key := .id)
    |> .withMade .id
    |> .refersBy Library.copyOf
    |> .referredToBy Library.loanOf
    |> .referredToBy Library.keptAs

def Loans.table: Sql.Table Library Loan :=
  Sql.table .loans (key := .id)
    |> .withMade .id
    |> .withUnique .request
    |> .refersBy Library.loanOf
    |> .refersBy Library.loanTo

def Reservations.table: Sql.Table Library Reservation :=
  Sql.table .reservations (key := .id)
    |> .withMade .id
    |> .withUniqueAll (.book, .member)
    |> .refersBy Library.reservationOf
    |> .refersBy Library.reservationBy
    |> .refersBy Library.keptAs

def Tables.all: List Sql.Described := [
  Members.table.described,
  Books.table.described,
  Copies.table.described,
  Loans.table.described,
  Reservations.table.described
]

-- Questions.

def memberById (id: Nat): Sql.Query Library Member := Members.table.all |> .whereIs .id id
def bookById (id: Nat): Sql.Query Library Book := Books.table.all |> .whereIs .id id
def bookByIsbn (isbn: Text): Sql.Query Library Book := Books.table.all |> .whereIs .isbn isbn
def copyById (id: Nat): Sql.Query Library Copy := Copies.table.all |> .whereIs .id id
def loanById (id: Nat): Sql.Query Library Loan := Loans.table.all |> .whereIs .id id
def loanByRequest (request: Text): Sql.Query Library Loan := Loans.table.all |> .whereIs .request request

--| The loans that are out now.
def out: Sql.Query Library Loan := Loans.table.all |> .where .returned Sql.isNull

--| What the member has at home.
def outTo (member: Nat): Sql.Query Library Loan := out |> .whereIs .member member

--| The loan that has the copy now, if one has.
def outOf (copy: Nat): Sql.Query Library Loan := out |> .whereIs .copy copy

--| The reservations that have a copy waiting on the shelf behind the desk.
def kept: Sql.Query Library Reservation := Reservations.table.all |> .where .copy Sql.notNull

def keptFor (member book: Nat): Sql.Query Library Reservation := kept |> .whereIs .member member |> .whereIs .book book

--| The members who still wait for a copy of the book, the first first.
def queue (book: Nat): Sql.Ordered Library Reservation Reservation :=
  Reservations.table.all |> .whereIs .book book |> .where .copy Sql.isNull |> .orderBy .id

--| The copies of the book that anybody may take: neither lent nor kept.
def free (book: Nat): Sql.Ordered Library Copy Copy :=
  Copies.table.all
    |> .whereIs .book book
    |> .whereNone out Library.loanOf.fromTarget
    |> .whereNone Reservations.table.all Library.keptAs.fromTarget
    |> .orderBy .id

--| The loans out now that were due before `day`, the longest overdue first, each with its member.
def overdue (day: Date): Sql.Ordered Library (Sql.Joined Loan Member) (Sql.Joined Loan Member) :=
  (out |> .where .due (Sql.lessThan day)).join Members.table.all Library.loanTo.toTarget
    |> .ordered (Sql.ascending .left.due)
    |> .thenBy (Sql.ascending .left.id)

--| The books whose title has `part` in it, by title.
def titled (part: Option Text): Sql.Ordered Library Book Book :=
  Books.table.all
    |> .whereGiven .title Sql.containsIgnoringCase part
    |> .ordered (Sql.byCodePoint .title).ascending
    |> .thenBy (Sql.ascending .id)

-- Changes.

def addBook (isbn title authors: Text): Sql.Add Library := Books.table.add (id => { id, isbn, title, authors })
def addCopy (book: Nat): Sql.Add Library := Copies.table.add (id => { id, book })

def lend (request: Text) (copy member: Nat) (due: Date): Sql.Add Library :=
  Loans.table.add (id => { id, request, copy, member, due, renewals = 0, returned = None })

def extend (loan: Nat) (due: Date) (renewals: Nat): Sql.Write Library :=
  Loans.table.set [Sql.to .due due, Sql.to .renewals renewals] .id (Sql.is loan)

def giveBack (loan: Nat) (day: Date): Sql.Write Library :=
  Loans.table.set [Sql.to .returned (Some day)] .id (Sql.is loan)

def reserve (book member: Nat): Sql.Add Library := Reservations.table.add (id => { id, book, member, copy = None })
def keep (reservation copy: Nat): Sql.Write Library :=
  Reservations.table.set [Sql.to .copy (Some copy)] .id (Sql.is reservation)
def collected (reservation: Nat): Sql.Write Library := Reservations.table.delete .id (Sql.is reservation)
