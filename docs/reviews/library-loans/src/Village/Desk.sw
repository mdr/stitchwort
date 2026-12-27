namespace Village

import Std (Fail, Http, List, Sql, Throw, byDecision)
import Std.Http (ApiError, Status)

theorem booksFit: Books.table.faults Schema.current = [] := byDecision
theorem readersFit: Readers.table.faults Schema.current = [] := byDecision
theorem loansFit: Loans.table.faults Schema.current = [] := byDecision

--| The service's tables, which `Sql.overPostgres` compares with the
--| schema once more at the start.
def Tables.all: List Sql.Described := [Books.table.described, Readers.table.described, Loans.table.described]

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
  Loans.table.all |> .whereIs (.book) book |> .where (.returned) Sql.isNull

--| What a reader has out, earliest due first.
def outFor (reader: Nat): Sql.Ordered Library Loan Out :=
  Loans.table.all
    |> .whereIs (.reader) reader
    |> .where (.returned) Sql.isNull
    |> .orderBy (.due)
    |> .thenBy (Sql.ascending (.id))
    |> .select
      (Sql.Choice.of ((loan book due: Nat) => ({ loan, book, due }: Out))
        |> .with (Sql.the (.id))
        |> .with (Sql.the (.book))
        |> .with (Sql.the (.due)))

--| The open loans due before `today`, with the reader's name, the one
--| longest overdue first.
def overdue (today: Nat): Sql.Ordered Library (Sql.Joined Loan Reader) Overdue :=
  Loans.table.all
    |> .where (.returned) Sql.isNull
    |> .where (.due) (Sql.atLeast today).not
    |> .join Readers.table.all Library.borrower.toTarget
    |> .ordered (Sql.ofLeft (.due)).ascending
    |> .thenBy (Sql.ofLeft (.id)).ascending
    |> .select
      (Sql.Choice.of ((loan book: Nat) (reader: Text) (due: Nat) => ({ loan, book, reader, due }: Overdue))
        |> .with (Sql.ofLeft (.id))
        |> .with (Sql.ofLeft (.book))
        |> .with (Sql.ofRight (.name))
        |> .with (Sql.ofLeft (.due)))

--| One more than the greatest number in use, read inside the caller's
--| transaction. The ability can't yet ask the database for a number.
def nextNumber (greatest: Option Int): Nat := match greatest with
  | Some n => n.natAbs + 1
  | None => 1

--| Registers a reader: the reader's new number.
def register (name: Text): {Sql Library, Fail, Throw ApiError} Nat := Sql.transaction (() =>
  let id := nextNumber (Readers.table.all |> .total (Sql.the (.id)).greatest |> .fetch)
  match (Readers.table.insert { id, name }).save with
    | Ok _ => id
    | Err (Sql.Clash.CantHold _ _ _) =>
      Http.refuse Status.unprocessable "bad_name" "a name can't hold the character U+0000"
    | Err _ => Http.refuse Status.conflict "try_again" "that number was taken meanwhile")

--| Lends `book` to `reader` on the day `today`: the loan's number.
--| Refused when the book is out, or the book or reader isn't known.
def lend (book reader today: Nat): {Sql Library, Fail, Throw ApiError} Nat := Sql.transaction (() =>
  if !((Books.table.all |> .whereIs (.id) book).any.fetch) then
    Http.refuse Status.notFound "no_such_book" "no book has that number"
  if !((Readers.table.all |> .whereIs (.id) reader).any.fetch) then
    Http.refuse Status.notFound "no_such_reader" "no reader has that number"
  if (openOf book).any.fetch then Http.refuse Status.conflict "book_out" "that book is out"
  let id := nextNumber (Loans.table.all |> .total (Sql.the (.id)).greatest |> .fetch)
  match (Loans.table.insert { id, book, reader, lent = today, due = today + loanDays, returned = None }).save with
    | Ok _ => id
    | Err _ => Http.refuse Status.conflict "try_again" "that number was taken meanwhile")

--| The loan `loan`, if it is still open.
def stillOut (loan: Nat): Sql.Condition Loan := ((Sql.is loan).on (.id)).and (Sql.isNull.on (.returned))

--| Takes back the book of loan `loan` on the day `today`.
def giveBack (loan today: Nat): {Sql Library, Fail, Throw ApiError} () := Sql.transaction (() =>
  if !((Loans.table.all |> .whereThat (stillOut loan)).any.fetch) then
    Http.refuse Status.notFound "no_open_loan" "no open loan has that number"
  match (Loans.table.setThat [Sql.to (.returned) (Some today)] (stillOut loan)).save with
    | Ok _ => ()
    | Err _ => Fail.fail "a return was refused")
