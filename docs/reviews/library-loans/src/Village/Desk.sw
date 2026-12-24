namespace Village

import Std (Fail, Http, Sql, Throw, byDecision)
import Std.Http (ApiError, Status)

theorem booksFit: Books.table.faults Schema.current = [] := byDecision
theorem readersFit: Readers.table.faults Schema.current = [] := byDecision
theorem loansFit: Loans.table.faults Schema.current = [] := byDecision

--| How long a book may be kept, in days.
def loanDays: Nat := 21

--| An overdue loan, as the desk is told of it.
@[json]
type Overdue = {
  @[json.digits] loan: Nat,
  @[json.digits] book: Nat,
  reader: Text,
  @[json.digits] due: Nat
}

--| A loan, as a reader is told of it.
@[json]
type Out = {
  @[json.digits] loan: Nat,
  @[json.digits] book: Nat,
  @[json.digits] due: Nat
}

--| The open loans of one book: none or one, by the first rule.
def openOf (book: Nat): Sql.Query Library Loan :=
  Loans.table.all |> .where (Loans.book.is book) |> .where Loans.returned.isNull

--| What a reader has out, earliest due first.
def outFor (reader: Nat): Sql.Ordered Library Loan Out :=
  Loans.table.all
    |> .where (Loans.reader.is reader)
    |> .where Loans.returned.isNull
    |> .orderBy Loans.due.ascending
    |> .thenBy Loans.id.ascending
    |> .select
      (Sql.Choice.of ((loan book due: Nat) => ({ loan, book, due }: Out))
        |> .with Loans.id.expr
        |> .with Loans.book.expr
        |> .with Loans.due.expr)

--| The open loans due before `today`, with the reader's name, the one
--| longest overdue first.
def overdue (today: Nat): Sql.Ordered Library (Sql.Joined Loan Reader) Overdue :=
  Loans.table.all
    |> .where Loans.returned.isNull
    |> .where (Loans.due.atLeast today).not
    |> .join Readers.table.all Library.borrower.toTarget
    |> .orderBy Loans.due.ofLeft.ascending
    |> .thenBy Loans.id.ofLeft.ascending
    |> .select
      (Sql.Choice.of ((loan book: Nat) (reader: Text) (due: Nat) => ({ loan, book, reader, due }: Overdue))
        |> .with Loans.id.ofLeft
        |> .with Loans.book.ofLeft
        |> .with Readers.name.ofRight
        |> .with Loans.due.ofLeft)

--| One more than the greatest number in use, read inside the caller's
--| transaction. The ability can't yet ask the database for a number.
def nextNumber (greatest: List (Option Int)): Nat := match greatest with
  | [Some n, .._] => n.natAbs + 1
  | _ => 1

--| Registers a reader: the reader's new number.
def register (name: Text): {Sql Library, Fail, Throw ApiError} Nat := Sql.transaction (() =>
  let id := nextNumber (Readers.table.all |> .total Readers.id.expr.greatest |> .fetch)
  match (Readers.table.insert { id, name }).save with
    | Ok _ => id
    | Err (Sql.Clash.CantHold _ _) =>
      Http.refuse Status.unprocessable "bad_name" "a name can't hold the character U+0000"
    | Err _ => Http.refuse Status.conflict "try_again" "that number was taken meanwhile")

--| Lends `book` to `reader` on the day `today`: the loan's number.
--| Refused when the book is out, or the book or reader isn't known.
def lend (book reader today: Nat): {Sql Library, Fail, Throw ApiError} Nat := Sql.transaction (() =>
  if (Books.table.all |> .where (Books.id.is book)).any.fetch != [True] then
    Http.refuse Status.notFound "no_such_book" "no book has that number"
  if (Readers.table.all |> .where (Readers.id.is reader)).any.fetch != [True] then
    Http.refuse Status.notFound "no_such_reader" "no reader has that number"
  if (openOf book).any.fetch == [True] then Http.refuse Status.conflict "book_out" "that book is out"
  let id := nextNumber (Loans.table.all |> .total Loans.id.expr.greatest |> .fetch)
  match (Loans.table.insert { id, book, reader, lent = today, due = today + loanDays, returned = None }).save with
    | Ok _ => id
    | Err _ => Http.refuse Status.conflict "try_again" "that number was taken meanwhile")

--| The loan `loan`, if it is still open.
def stillOut (loan: Nat): Sql.Condition Loan := (Loans.id.is loan).and Loans.returned.isNull

--| Takes back the book of loan `loan` on the day `today`.
def giveBack (loan today: Nat): {Sql Library, Fail, Throw ApiError} () := Sql.transaction (() =>
  if (Loans.table.all |> .where (stillOut loan)).any.fetch != [True] then
    Http.refuse Status.notFound "no_open_loan" "no open loan has that number"
  match (Loans.table.set [Loans.returned.to (Some today)] (stillOut loan)).save with
    | Ok _ => ()
    | Err _ => Fail.fail "a return was refused")
