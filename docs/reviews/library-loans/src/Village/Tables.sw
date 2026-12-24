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
def Library.ofBook: Sql.Link Library Loan Book := {
  table = "loans",
  column = Sql.field (.book),
  rows = .loans,
  target = "books",
  key = Sql.field (.id),
  targetRows = .books
}

--| loans.reader → readers.id
def Library.borrower: Sql.Link Library Loan Reader := {
  table = "loans",
  column = Sql.field (.reader),
  rows = .loans,
  target = "readers",
  key = Sql.field (.id),
  targetRows = .readers
}

def Books.table: Sql.Table Library Book := {
  name = "books",
  shape = Sql.Shape.of ((id: Nat) (title: Text) => { id, title }) |> .with (.id) |> .with (.title),
  whole = book => byComputing,
  key = Sql.unique (.id),
  referredBy = [Library.ofBook.back],
  rows = .books,
  put = library rows => { library | books = rows },
  stored = library rows => byComputing
}

def Readers.table: Sql.Table Library Reader := {
  name = "readers",
  shape = Sql.Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with (.id) |> .with (.name),
  whole = reader => byComputing,
  key = Sql.unique (.id),
  referredBy = [Library.borrower.back],
  rows = .readers,
  put = library rows => { library | readers = rows },
  stored = library rows => byComputing
}

def Loans.table: Sql.Table Library Loan := {
  name = "loans",
  shape = Sql.Shape.of ((id book reader lent due: Nat) (returned: Option Nat) =>
    { id, book, reader, lent, due, returned })
    |> .with (.id)
    |> .with (.book)
    |> .with (.reader)
    |> .with (.lent)
    |> .with (.due)
    |> .with (.returned),
  whole = loan => byComputing,
  key = Sql.unique (.id),
  references = [Library.ofBook.out, Library.borrower.out],
  rows = .loans,
  put = library rows => { library | loans = rows },
  stored = library rows => byComputing
}
