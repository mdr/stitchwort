-- Every refusal the model answers for a row pointed at, through
-- `Sql.overPostgres` on a real PostgreSQL (SW-8044): a loan of a book
-- that isn't there (`Missing`), a book removed or renumbered while a loan
-- points at it (`StillUsed`), alone, as a step of a longer write, inside a
-- transaction that goes on, and in an add; and a row that breaks two
-- constraints at once. The same lines are asked of `Sql.onModel`, both
-- ways. refused.sh runs it, with the tables' foreign keys named by hand,
-- not as PostgreSQL would name them.
--
-- `-- PORT unread` is another trial (SW-8181), with a loan in the table whose
-- number the program's type can't hold: a transaction with a read of it in
-- it fails and saves nothing, even if its body catches the read's failure.

import Std (Bool, Clock, Entropy, Fail, IO, List, Nat, Net, Option, Postgres, Result, Sql, Text, Throw, byDecision)
import Std.Sql.Way (Kept, Reversed)

type Book = { id: Nat }
type Loan = { id: Nat, book: Nat }
type Slip = { id: Nat, book: Nat }
type Library = { books: List Book, loans: List Loan, slips: List Slip }

def Library.loanOf: Sql.Link Library Loan Book := {
  table = "loans",
  column = Sql.field (.book),
  rows = .loans,
  target = "books",
  key = Sql.field (.id),
  targetRows = .books
}

def Library.slipOf: Sql.Link Library Slip Book := {
  table = "slips",
  column = Sql.field (.book),
  rows = .slips,
  target = "books",
  key = Sql.field (.id),
  targetRows = .books
}

def Books.table: Sql.Table Library Book := {
  name = "books",
  shape = Sql.Shape.of ((id: Nat) => { id }) |> .with (.id),
  whole = book => byComputing,
  key = Sql.unique (.id),
  referredBy = [Library.loanOf.back, Library.slipOf.back],
  rows = .books,
  put = library rows => { library | books = rows },
  stored = library rows => byComputing
}

def Loans.table: Sql.Table Library Loan := {
  name = "loans",
  shape = Sql.Shape.of ((id book: Nat) => { id, book }) |> .with (.id) |> .with (.book),
  whole = loan => byComputing,
  key = Sql.unique (.id),
  references = [Library.loanOf.out],
  rows = .loans,
  put = library rows => { library | loans = rows },
  stored = library rows => byComputing
}

--| Slips are numbered by the database.
def Slips.table: Sql.Table Library Slip := {
  name = "slips",
  shape = Sql.Shape.of ((id book: Nat) => { id, book }) |> .with (.id) |> .with (.book),
  whole = slip => byComputing,
  key = Sql.unique (.id),
  references = [Library.slipOf.out],
  made = Some (Sql.column (.id)),
  rows = .slips,
  put = library rows => { library | slips = rows },
  stored = library rows => byComputing
}

--| The tables as refused.sh makes them.
def schema: Sql.Schema := {
  tables = [
    {
      name = "books",
      columns = [{ name = "id", kind = Sql.Kind.IntegerKind, nullable = False }],
      key = ["id"],
      unique = [],
      references = []
    },
    {
      name = "loans",
      columns = [
        { name = "id", kind = Sql.Kind.IntegerKind, nullable = False },
        { name = "book", kind = Sql.Kind.IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "book", target = "books", key = "id" }]
    },
    {
      name = "slips",
      columns = [
        { name = "id", kind = Sql.Kind.IntegerKind, nullable = False, made = True },
        { name = "book", kind = Sql.Kind.IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [{ column = "book", target = "books", key = "id" }]
    }
  ]
}

--| What refused.sh stores before the trial.
def start: Library := { books = [{ id = 1 }, { id = 2 }], loans = [{ id = 1, book = 1 }], slips = [] }

def how: (saved: Result () Sql.Clash) → Text
  | Ok _ => "saved"
  | Err clash => "refused: ${clash}"

def made: (saved: Result Nat Sql.Clash) → Text
  | Ok _ => "saved, and a number made"
  | Err clash => "refused: ${clash}"

--| A loan refused and then one saved, in one transaction that commits.
def twoLoans (): {Sql Library, Fail, Throw Text} Text := Sql.transaction (() =>
  let stray := (Loans.table.insert { id = 5, book = 9 }).save
  let good := (Loans.table.insert { id = 6, book = 2 }).save
  "${how stray}, then ${how good}")

def trial (): {Sql Library, Fail} List Text :=
  let missing := (Loans.table.insert { id = 2, book = 9 }).save
  let used := (Books.table.delete (.id) (Sql.is 1)).save
  let both := (Loans.table.insert { id = 1, book = 9 }).save
  let step := ((Books.table.insert { id = 3 }).then (Loans.table.insert { id = 3, book = 9 })).save
  let inside := match Throw.toResult twoLoans with
    | Ok said => said
    | Err why => why
  let slipless := (Slips.table.add (id => { id, book = 9 })).save
  let slip := (Slips.table.add (id => { id, book = 2 })).save
  let moved := (Loans.table.set [Sql.to (.book) 9] (.id) (Sql.is 1)).save
  let replaced := (Loans.table.change { id = 1, book = 9 }).save
  let renumbered := (Books.table.set [Sql.to (.id) 50] (.id) (Sql.is 1)).save
  let free := (Books.table.delete (.id) (Sql.is 3)).save
  let books := Books.table.all.fetch
  let loans := Loans.table.all.fetch
  let slips := Slips.table.all.fetch
  [
    "a loan of a book that isn't there: ${how missing}",
    "a book removed while a loan points at it: ${how used}",
    "a loan whose number is taken and whose book isn't there: ${how both}",
    "a book, then a loan of a book that isn't there, as one write: ${how step}",
    "in a transaction, a stray loan and then a good one: ${inside}",
    "a slip, numbered by the database, for a book that isn't there: ${made slipless}",
    "a slip for a book that is: ${made slip}",
    "a loan moved to a book that isn't there, by set: ${how moved}",
    "the same by replacing the row: ${how replaced}",
    "a book renumbered while a loan points at it: ${how renumbered}",
    "a book nobody points at, removed (there was none): ${how free}",
    "books afterwards: ${(books.map (book => book.id.toText)).sort.joinWith ", "}",
    "loans afterwards: ${(loans.map (loan => "${loan.id} of book ${loan.book}")).sort.joinWith ", "}",
    "slips afterwards, by book: ${(slips.map (slip => slip.book.toText)).sort.joinWith ", "}"
  ]

--| The loans' numbers again, as SQL text.
def loanNumbers: Sql.Checked schema Nat Nat := {
  written = Sql.written "select id from loans where id < $1" (Sql.Shape.of (id => id) |> .column "id" (id => id)),
  fits = byDecision
}

--| Lends book 2, reads, and catches the read's failure: then `next`.
def lending (id: Nat) (read: () → {Sql Library, Fail} Nat) (next: () → {Sql Library, Fail, Throw Text} Text):
    {Sql Library, Fail, Throw Text} Text :=
  Sql.transaction (() =>
    let _ := (Loans.table.insert { id, book = 2 }).save
    match Fail.toResult read with
      | Ok loans => "read ${loans}"
      | Err _ => next ())

def ended (prog: () → {Sql Library, Fail, Throw Text} Text): {Sql Library} Text :=
  match Fail.toResult (() => Throw.toResult prog) with
    | Ok (Ok said) => "answered ${said}"
    | Ok (Err why) => "refused: ${why}"
    | Err why => "failed: ${why}"

def unread (): {Sql Library} List Text := [
  "read with pipes, then returned: "
    ++ ended (() => lending 90 (() => Loans.table.all.fetch.length) (() => "kept the loan")),
  "read as SQL text, then returned: "
    ++ ended (() => lending 91 (() => (loanNumbers.fetch 1000).length) (() => "kept the loan")),
  "read with pipes, then refused: "
    ++ ended (() => lending 92 (() => Loans.table.all.fetch.length) (() => Throw.throw "seen")),
  "read outside a transaction: " ++ ended (() => "${Loans.table.all.fetch.length}"),
  "a loan after them all: " ++ ended (() => how (Loans.table.insert { id = 93, book = 2 }).save)
]

def onModel (way: Sql.Way): Result (List Text) Text := (Sql.onModel start way (() => Fail.toResult trial)).snd

def run (settings: Postgres.Settings): {Net, Clock, Entropy, IO} () :=
  match Fail.toResult (() => Sql.overPostgres settings schema trial) with
    | Err why => IO.print "failed: ${why}"
    | Ok lines =>
      lines.forEach IO.print
      IO.print "the model says the same lines, rows kept in order: ${onModel Kept == Ok lines}"
      IO.print "the model says the same lines, rows reversed: ${onModel Reversed == Ok lines}"

def runUnread (settings: Postgres.Settings): {Net, Clock, Entropy, IO} () :=
  match Fail.toResult (() => Sql.overPostgres settings schema unread) with
    | Err why => IO.print "failed: ${why}"
    | Ok lines => lines.forEach IO.print

def desk (port: Nat): Postgres.Settings := { address = { host = "127.0.0.1", port }, user = "desk", database = "desk" }

def main (): {IO, Fail, Partial} () := match IO.args () with
  | [port] if port.toNat.isSome =>
    Net.real (() => Entropy.system (() => Clock.real (() => run (desk (port.toNat.getOr 0)))))
  | [port, "unread"] if port.toNat.isSome =>
    Net.real (() => Entropy.system (() => Clock.real (() => runUnread (desk (port.toNat.getOr 0)))))
  | _ => IO.print "usage: PORT [unread]"
