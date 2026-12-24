namespace Village

import Std (Sql)

--| A book the library owns.
type Book = { id: Nat, title: Text }

--| Someone who may borrow.
type Reader = { id: Nat, name: Text }

--| One borrowing. Days are counted from the start of 1970. `returned` is
--| the day the book came back, and `None` while it is still out.
type Loan = {
  id: Nat,
  book: Nat,
  reader: Nat,
  lent: Nat,
  due: Nat,
  returned: Option Nat
}

--| Everything the library's database holds.
type Library = { books: List Book, readers: List Reader, loans: List Loan }

def Loan.isOpen (loan: Loan): Bool := loan.returned.isNone

--| loans.book → books.id
def Library.ofBook: Sql.Link Library Loan Book := Sql.link "loans" (.loans) (.book) "books" (.books) (.id)

--| loans.reader → readers.id
def Library.borrower: Sql.Link Library Loan Reader := Sql.link "loans" (.loans) (.reader) "readers" (.readers) (.id)

def Books.table: Sql.Table Library Book :=
  Sql.table "books"
    (.books)
    (Sql.Shape.of ((id: Nat) (title: Text) => { id, title }) |> .with (.id) |> .with (.title))
    (whole := book => byComputing)
    (key := (.id))
    |> .withReferrer Library.ofBook

def Readers.table: Sql.Table Library Reader :=
  Sql.table "readers"
    (.readers)
    (Sql.Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with (.id) |> .with (.name))
    (whole := reader => byComputing)
    (key := (.id))
    |> .withReferrer Library.borrower

def Loans.table: Sql.Table Library Loan :=
  Sql.table "loans"
    (.loans)
    (Sql.Shape.of ((id book reader lent due: Nat) (returned: Option Nat) => { id, book, reader, lent, due, returned })
      |> .with (.id)
      |> .with (.book)
      |> .with (.reader)
      |> .with (.lent)
      |> .with (.due)
      |> .with (.returned))
    (whole := loan => byComputing)
    (key := (.id))
    |> .withReference Library.ofBook
    |> .withReference Library.borrower
