namespace Village

import Std (Sql)

--| A book the library owns.
@[sql]
type Book = { id: Nat, title: Text }

--| Someone who may borrow.
@[sql]
type Reader = { id: Nat, name: Text }

--| One borrowing. Days are counted from the start of 1970. `returned` is
--| the day the book came back, and `None` while it is still out.
@[sql]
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

def Books.table: Sql.Table Library Book := Sql.tableOf "books" (.books) (key := (.id)) |> .withReferrer Library.ofBook

def Readers.table: Sql.Table Library Reader :=
  Sql.tableOf "readers" (.readers) (key := (.id)) |> .withReferrer Library.borrower

def Loans.table: Sql.Table Library Loan :=
  Sql.tableOf "loans" (.loans) (key := (.id)) |> .withReference Library.ofBook |> .withReference Library.borrower
