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

def Books.id: Sql.Column Book Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Books.title: Sql.Column Book Text := { name = "title", get = .title, put = r x => { r | title = x } }

def Readers.id: Sql.Column Reader Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Readers.name: Sql.Column Reader Text := { name = "name", get = .name, put = r x => { r | name = x } }

def Loans.id: Sql.Column Loan Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Loans.book: Sql.Column Loan Nat := { name = "book", get = .book, put = r x => { r | book = x } }
def Loans.reader: Sql.Column Loan Nat := { name = "reader", get = .reader, put = r x => { r | reader = x } }
def Loans.lent: Sql.Column Loan Nat := { name = "lent", get = .lent, put = r x => { r | lent = x } }
def Loans.due: Sql.Column Loan Nat := { name = "due", get = .due, put = r x => { r | due = x } }
def Loans.returned: Sql.Column Loan (Option Nat) :=
  { name = "returned", get = .returned, put = r x => { r | returned = x } }

--| loans.book → books.id
def Library.ofBook: Sql.Link Library Loan Book := {
  table = "loans",
  column = Loans.book.field,
  rows = .loans,
  target = "books",
  key = Books.id.field,
  targetRows = .books
}

--| loans.reader → readers.id
def Library.borrower: Sql.Link Library Loan Reader := {
  table = "loans",
  column = Loans.reader.field,
  rows = .loans,
  target = "readers",
  key = Readers.id.field,
  targetRows = .readers
}

def Books.table: Sql.Table Library Book := {
  name = "books",
  shape = Sql.Shape.of ((id: Nat) (title: Text) => { id, title }) |> .with Books.id |> .with Books.title,
  whole = book => byComputing,
  key = Books.id.unique,
  referredBy = [Library.ofBook.back],
  rows = .books,
  put = library rows => { library | books = rows },
  stored = library rows => byComputing
}

def Readers.table: Sql.Table Library Reader := {
  name = "readers",
  shape = Sql.Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with Readers.id |> .with Readers.name,
  whole = reader => byComputing,
  key = Readers.id.unique,
  referredBy = [Library.borrower.back],
  rows = .readers,
  put = library rows => { library | readers = rows },
  stored = library rows => byComputing
}

def Loans.table: Sql.Table Library Loan := {
  name = "loans",
  shape = Sql.Shape.of ((id book reader lent due: Nat) (returned: Option Nat) =>
    { id, book, reader, lent, due, returned })
    |> .with Loans.id
    |> .with Loans.book
    |> .with Loans.reader
    |> .with Loans.lent
    |> .with Loans.due
    |> .with Loans.returned,
  whole = loan => byComputing,
  key = Loans.id.unique,
  references = [Library.ofBook.out, Library.borrower.out],
  rows = .loans,
  put = library rows => { library | loans = rows },
  stored = library rows => byComputing
}
