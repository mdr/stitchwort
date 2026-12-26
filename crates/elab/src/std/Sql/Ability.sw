import Sql.Answer (Known, Cells, Broken)
import Sql.Mark (Begin, Commit, TakeBack, Spoil, Unmeant)
import Sql.Wrong (NoColumn, NotOne)

--| The `Sql` ability: a program's reads and writes of the database whose
--| model is `db`. A handler asks with `fetch`, writes with `save`, and
--| does both as one with [`Sql.transaction`]; what answers is chosen
--| outside it. [`Sql.onModel`] answers from a `db` value, so a test needs
--| no database and a theorem about a handler computes.
--|
--|   import Std (Fail, Sql, Throw)
--|   import Std.Sql.Way (Kept)
--|
--|   @[sql]
--|   type Courier = { id: Nat, name: Text }
--|
--|   type Depot = { couriers: List Courier }
--|
--|   def Couriers.table: Sql.Table Depot Courier := Sql.table .couriers (key := .id)
--|
--|   --| Hires a courier, unless one has the number: the names afterwards.
--|   def hire (courier: Courier): {Sql Depot, Fail, Throw Text} List Text := Sql.transaction (() =>
--|     match (Couriers.table.insert courier).save with
--|       | Err _ => Throw.throw "taken"
--|       | Ok _ => (Couriers.table.all |> .orderBy (.id)).fetch.map .name)
--|
--|   def depot: Depot := { couriers = [{ id = 7, name = "Swift" }] }
--|
--|   test "hired, on the model" :=
--|     (Sql.onModel depot Kept (() => Fail.toResult (() => Throw.toResult (() => hire { id = 8, name = "Hare" })))).snd
--|       == Ok (Ok ["Swift", "Hare"])
--|
--|   test "a number that is taken: refused, and the depot as it was" :=
--|     Sql.onModel depot Kept (() => Fail.toResult (() => Throw.toResult (() => hire { id = 7, name = "Hare" })))
--|       == (depot, Ok (Err "taken"))
--|
--| A row has one `Sql`, of one database: a function can't read two
--| databases, though each of two functions can read its own.
--|
--| Proofs: under [`Sql.onModel`] a read is its meaning and a write is its
--| `apply` ([`Sql.fetchOnModel`], [`Sql.saveOnModel`]), by computing, so a
--| theorem about a handler splits on what its reads found and whether its
--| writes were saved. Whichever [`Sql.Way`] the model answers, it is an
--| answer a database may give ([`Sql.Query.fetchAllowed`] and its
--| likes), so a theorem about every allowed answer covers a handler that
--| is one operation or one [`Sql.transaction`]. A handler that does more
--| than that is answered by the model as if nobody else used the
--| database; on a real one, another request may change it between two of
--| its operations. State a rule about a handler with [`Sql.keeps`], which
--| allows for that and is proved the same way.
-- docs/proposals/sql-ability.md is the design (SW-7980), and its probes
-- the evidence. D4201, D4203, D4205, D4208.

--| Which of the answers a database may give the model gives.
--|
--| `orders` is for the reads: the first list says how the rows of the
--| program's first read come, the second is for the second read, and so on
--| ([`Sql.Way.asked`]), so two reads of the same rows may give them in two
--| orders, as a database may. Each number picks a row by its place among
--| those left, counted from 0: `[1]` puts the second row first, and `[2, 1]`
--| gives the third, the second and the first of three. The rows not picked
--| come after, as they were, and a number past the end picks none. The tied
--| rows of an ordered read follow it too. Every order of the rows is some
--| way's ([`Sql.Way.arrangeEvery`]), and so is every answer a database may
--| give to a read ([`Sql.Query.fetchEvery`], [`Sql.Ordered.fetchEvery`] and
--| their likes), so a theorem about every `way` leaves none out.
--|
--| `reversed` turns the rows of every read round before anything is
--| picked. It is for tests ([`Sql.Way.Reversed`]).
--|
--| `numbers` are the numbers the database makes for the program's adds
--| ([`Sql.Add.save`]), the first add's first. One that some row has can't
--| be made and is passed over, and when there are none left the model
--| makes one above every row's ([`Sql.Way.number`]). A theorem about every
--| `way` is about every number a database may make. That is
--| proved, for one add ([`Sql.Add.onModelEvery`]) and for several, each
--| leaving the later ones their numbers ([`Sql.Add.allOnModelEvery`]).
--|
--| `afterFailures` are the `numbers` for after the first failure of the
--| database, for after the second, and so on
--| ([`Sql.keepsThroughFailures`]): what failed may be saved after all,
--| with numbers of its own. `ordersAfterFailures` are the `orders` for then,
--| in the same manner, since what failed may have read as well. `busy` says
--| of each of those failures whether, if it is a transaction's, only other
--| transactions were in its way ([`Sql.Fault`]); the ones it doesn't reach
--| are of a broken database.
--|
--| A test uses [`Sql.Way.Kept`] and [`Sql.Way.Reversed`]. One that passes
--| one way and not the other leans on an order or a number no database
--| promises. They are two ways of many, not the type's constructors, and
--| neither puts a middle row first: `{ Kept | orders = [[1]] }` does.
--|
--| **In a proof** a program's first read is answered `way`, the second
--| `way.asked`, the third `way.asked.asked`, and one after a caught failure
--| `way.failed`. So for a handler that reads twice:
--|
--|     match room: (roomById id).first.means way building with
--|       | None => before
--|       | Some _ =>
--|         match clash: (inTheWay id).first.means way.asked building with
--|           …
--|
--| Adds aren't counted for a read, nor reads for an add: the first add is
--| `add.onModel way building` there too. `any` and a total are reads, and
--| counted, though their answers don't depend on the way.
type Sql.Way = {
  reversed: Bool,
  orders: List (List Nat) := [],
  numbers: List Nat := [],
  afterFailures: List (List Nat) := [],
  ordersAfterFailures: List (List (List Nat)) := [],
  busy: List Bool := []
}

--| Rows as the model keeps them, and each new number one above every
--| row's.
def Sql.Way.Kept: Sql.Way := { reversed = False }

--| Rows the other way round, and each new number two above every row's.
def Sql.Way.Reversed: Sql.Way := { reversed = True }

--| The rows in the order of the picks, each a place among the rows left, and
--| then the rows not picked. A pick past the end is passed over.
def Sql.Way.picked: (picks: List Nat) → (rows: List a) → List a
  | [], rows => rows
  | [pick, ..later], rows =>
    match rows.get pick with
      | Some row => [row, ..Sql.Way.picked later (rows.removeAt pick)]
      | None => Sql.Way.picked later rows

--| The rows of the next read, as they come this way.
def Sql.Way.arrange (way: Sql.Way) (rows: List a): List a :=
  Sql.Way.picked (way.orders.head.getOr []) (if way.reversed then rows.reverse else rows)

--| The way, but that the next read's rows come in the order of `picks`.
def Sql.Way.picking (way: Sql.Way) (picks: List Nat): Sql.Way :=
  { way | reversed = False, orders = [picks, ..way.orders.drop 1] }

--| The way after a read: its order is used.
def Sql.Way.asked (way: Sql.Way): Sql.Way := { way | orders = way.orders.drop 1 }

--| The way after an add: its number is used.
def Sql.Way.next (way: Sql.Way): Sql.Way := { way | numbers = way.numbers.drop 1 }

--| The way after a failure of the database.
def Sql.Way.failed (way: Sql.Way): Sql.Way := { way |
  orders = way.ordersAfterFailures.head.getOr [],
  ordersAfterFailures = way.ordersAfterFailures.drop 1,
  numbers = way.afterFailures.head.getOr [],
  afterFailures = way.afterFailures.drop 1,
  busy = way.busy.drop 1
}

--| Why a database's handler didn't do what a [`Sql.Mark`] asked. `why` is
--| for a log. `busy` is said of a transaction that met another on its last
--| try, and so can be expected to go through if it is asked for again: not
--| of a database that can't be reached or refuses the program, a statement
--| that is refused, or a connection lost on the last try, any of which may
--| be so each time.
type Sql.Fault = { why: Text, busy: Bool := False }

--| A read: what is sent, what it means on the model (given the way round
--| the model answers), and how a database's answer is read: its heading
--| (each column's name and type number) and its rows of texts and nulls.
--| Every query type becomes one (`query.reading`), and so can SQL text
--| with a meaning written beside it.
--|
--| Nothing checks that `means` says what `statement` and `read` do. In
--| the ones the library makes, it does; in one made by hand it is the
--| author's word, as a [`Sql.Meant`]'s meaning is, and every theorem about
--| a program that fetches it leans on that.
@[audit.byWord]
type Sql.Reading (db: Type) (a: Type) = {
  statement: Sql.Statement,
  means: Sql.Way → db → a,
  read: List (Text, Nat) → List (List (Option Text)) → Result a Sql.Unread
}

--| What a handler answers a read with: the model's state and the way
--| round it answers (a model reads nothing back), or a database's heading
--| and rows.
--|
--| It tells the model from a database, so a program that performs
--| `Sql.ask` itself and looks at the answer can do one thing on the model,
--| where theorems are proved, and another on a database. The library's
--| reads never show a program which it was. `stitchwort audit` names the
--| definitions of a program that perform `Sql.ask`.
-- Not an abstract type: its reader would then be sealed, and no proof about
-- a handler would compute through a fetch (SW-8187).
@[audit.byWord]
type Sql.Answer (db: Type) =
  | Known (state: db) (way: Sql.Way)
  | Cells (heading: List (Text, Nat)) (rows: List (List (Option Text)))
  | Broken (why: Text) -- a real database gave no answer; the model never says this

--| What only [`Sql.transaction`] holds, and every edge of one carries: a
--| program can't make one, so it can't begin or end a transaction by
--| hand. That is what lets a real database's handler run a transaction
--| again: between a transaction's marks there is only the body
--| `Sql.transaction` was given, whose row is closed.
--|
--| It is an abstract type with nothing to read. A handler of [`Sql`]
--| written outside the library is passed marks and may pass them on. One
--| written to keep a mark, or the `Sql.Closed` in it, and perform it
--| later does begin a transaction by hand, and one that drops a mark can
--| leave a transaction open: that is not shut, and such a program has no
--| promise from a database's handler.
abstract type Sql.Closed = | Token

--| A transaction's edges: its start, its end with everything saved, and
--| its end with everything it saved taken back. Each needs a
--| [`Sql.Closed`], so only [`Sql.transaction`] makes them.
--|
--| `Spoil` is no edge. It says that a read's answer didn't read, which
--| only the program can find out: whatever is open can then only fail,
--| even if the program catches the read's `Fail`. The library's reads
--| send it ([`Sql.unreadable`]). A database's handler breaks the open
--| transaction; outside one, and on the model, it changes nothing. A
--| program may send one itself. The model then saves a transaction that a
--| database fails, which is nothing new: any transaction may fail
--| ([`Sql.keepsThroughFailures`]).
--|
--| `Unmeant` is no edge either. It says that the model was asked an SQL
--| text that has no meaning there, so a database would answer what the
--| model can't. [`Sql.Checked.fetch`] sends it, on the model only, before
--| it fails. Nothing can then be proved of the program with
--| [`Sql.keeps`] and its likes ([`Sql.NeedsMeaning`]); every handler,
--| [`Sql.onModel`] included, takes no notice of it.
type Sql.Mark =
  | Begin (closed: Sql.Closed)
  | Commit (closed: Sql.Closed)
  | TakeBack (closed: Sql.Closed)
  | Spoil (why: Text)
  | Unmeant (text: Text)

--| The operations, which are the library's own: a program reads with
--| `fetch`, writes with `save` and joins them with [`Sql.transaction`].
--| `ask` is a read. `write` saves all of a write or none of it, and
--| answers the constraint that refused it. `add` does the same for an
--| insert whose key the database makes, and answers the number made.
--| `mark` is a transaction's
--| edge; marks nest, an inner `TakeBack` undoing only what was saved
--| since its own `Begin`. It also says that an answer didn't read
--| (`Spoil`), or that a text has no meaning on the model (`Unmeant`).
--|
--| Each can also answer that the database is broken (`Broken`, or `Err`
--| with the reason), which `fetch`, `save` and [`Sql.transaction`] turn
--| into a `Fail` where the program asked; of a transaction it also says
--| whether it was only `busy` ([`Sql.Fault`]). Only a real database's handler
--| answers so: [`Sql.onModel`] never does.
ability Sql (db: Type) where
  ask: Sql.Statement → {Sql db} Sql.Answer db
  write: Sql.Write db → {Sql db} Result (Result () Sql.Clash) Text
  add: Sql.Add db → {Sql db} Result (Result Nat Sql.Clash) Text
  mark: Sql.Mark → {Sql db} Result () Sql.Fault

--| Fails because a database's answer didn't read, naming the table, the
--| column and what was wrong, and spoils the open transaction, if there is
--| one: it then fails too, with the same reason, though the program catch
--| this. Without that a program could catch the failure and have the
--| transaction saved, which no theorem about the model has looked at.
def Sql.unreadable (unread: Sql.Unread): {Sql db, Fail} a :=
  let why := "the database's answer doesn't read: ${unread.words}"
  let _ := Sql.mark (Spoil why)
  Fail.fail why

--| The read's answer. Fails only on a real database: when it is broken,
--| or when what it sends back doesn't read as the read's rows (the tables
--| have changed under the program, or a row holds what the program's type
--| can't, such as a negative number for a `Nat`). Either way a
--| transaction it was in can only fail.
@[shared.read "the database"]
def Sql.Reading.fetch (reading: Sql.Reading db a): {Sql db, Fail} a := match Sql.ask reading.statement with
  | Known state way => reading.means way state
  | Cells heading rows =>
    match reading.read heading rows with
      | Ok answer => answer
      | Err unread => Sql.unreadable unread
  | Broken why => Fail.fail why

--| Reads a database's rows one by one with `read`: the first row that
--| doesn't fit is the answer, and a row that isn't as long as the heading
--| is reported as a missing column of `name`.
def Sql.Reading.rowsRead (name: Text) (read: List Sql.Cell → Result row Sql.Unread)
    (heading: List (Text, Nat)) (rows: List (List (Option Text))):
    Result (List row) Sql.Unread :=
  Result.traverse rows (values =>
    match Sql.Cell.zip heading values with
      | Some cells => read cells
      | None => Err { table = name, column = "", wrong = NoColumn })

--| The read of a statement that answers rows in no order: on the model,
--| `rows` arranged the model's way.
@[audit.byWord]
def Sql.Reading.unordered (statement: Sql.Statement) (name: Text)
    (rows: db → List row) (read: List Sql.Cell → Result row Sql.Unread):
    Sql.Reading db (List row) :=
  { statement, means = way state => way.arrange (rows state), read = Sql.Reading.rowsRead name read }

--| The query as a read.
def Sql.Query.reading (query: Sql.Query db row): Sql.Reading db (List row) :=
  Sql.Reading.unordered query.statement query.table query.rows query.read

--| A join, or anything else to choose from, as a read of all its rows.
def Sql.From.reading (from: Sql.From db row): Sql.Reading db (List row) :=
  Sql.Reading.unordered from.statement from.name from.rows from.read

--| A finished select (chosen columns) as a read.
def Sql.Rows.reading (rows: Sql.Rows db row): Sql.Reading db (List row) :=
  Sql.Reading.unordered rows.statement "the answer" rows.rows rows.read

--| A one-answer read (`any`, a total) as a read: the model's answer,
--| either way round. A database must send exactly one row.
def Sql.One.reading (one: Sql.One db a): Sql.Reading db a := {
  statement = one.statement,
  means = way state => one.value state,
  read = heading rows =>
    match Sql.Reading.rowsRead "the answer" one.read heading rows with
      | Ok [answer] => Ok answer
      | Ok others => Err { table = "the answer", column = "", wrong = NotOne others.length }
      | Err unread => Err unread
}

--| The first of the query's rows as a read, or `None` when it has none:
--| for a read by key, which has one row or none. When the query has
--| several rows the answer is one of them and nothing says which, on
--| the model (the first, the model's way round) as on a database. For the
--| first in an order, order the query first: [`Sql.Ordered.first`].
def Sql.Query.first (query: Sql.Query db row): Sql.Reading db (Option row) := {
  statement = query.statement,
  means = way state => (query.reading.means way state).head,
  read = heading rows => (query.reading.read heading rows).map (.head)
}

--| The ordered rows as a read: tied rows come the model's way round.
def Sql.Ordered.reading (ordered: Sql.Ordered db row out): Sql.Reading db (List out) := {
  statement = ordered.statement,
  means = way state => ordered.cut ((way.arrange (ordered.rows state)).sortOn ordered.rank),
  read = Sql.Reading.rowsRead ordered.name ordered.read
}

--| The first row in the order as a read, or `None` when there is none:
--| "the oldest waiting job" is
--|
--|   Jobs.table.all
--|     |> .whereIs (.waiting) True
--|     |> .orderBy (.opened)
--|     |> .thenBy (Sql.ascending (.id))
--|     |> .first
--|     |> .fetch
--|
--| It is sent as the same query with `limit 1`. No row comes before the
--| one answered ([`Sql.Ordered.firstBefore`]). Where several are tied for
--| the first place it is one of them, and nothing says which
--| ([`Sql.Ordered.firstTied`]), so end the order with a key, as here, to
--| leave no ties ([`Sql.Ordered.firstOnly`]).
--|
--| A null comes last going up and first going down. So the newest job, by
--| `Sql.descending (.opened)`, is one with no moment if there is one:
--| leave those out first, `.where (.opened) Sql.notNull`.
def Sql.Ordered.first (ordered: Sql.Ordered db row out): Sql.Reading db (Option out) :=
  let one := ordered.one
  {
    statement = one.statement,
    means = way state => (one.reading.means way state).head,
    read = heading rows => (one.reading.read heading rows).map .head
  }

--| The groups as a read.
def Sql.Groups.reading (groups: Sql.Groups db k t): Sql.Reading db (List (Sql.Group k t)) :=
  Sql.Reading.unordered groups.statement groups.name groups.rows groups.read

--| The query's rows, in an order that means nothing: order the query, or
--| sort them, before leaning on it.
def Sql.Query.fetch (query: Sql.Query db row): {Sql db, Fail} List row := query.reading.fetch

--| All the rows of a join, in an order that means nothing.
def Sql.From.fetch (from: Sql.From db row): {Sql db, Fail} List row := from.reading.fetch

--| The select's rows, in an order that means nothing.
def Sql.Rows.fetch (rows: Sql.Rows db row): {Sql db, Fail} List row := rows.reading.fetch

--| The one answer of `any` or of a total over all the rows: `if
--| (openOf book).any.fetch then …`, `(all.total Sql.count).fetch + 1`.
def Sql.One.fetch (one: Sql.One db a): {Sql db, Fail} a := one.reading.fetch

--| The rows in their order, cut to the limit; tied rows in any order.
def Sql.Ordered.fetch (ordered: Sql.Ordered db row out): {Sql db, Fail} List out := ordered.reading.fetch

--| The groups, in an order that means nothing.
def Sql.Groups.fetch (groups: Sql.Groups db k t): {Sql db, Fail} List (Sql.Group k t) := groups.reading.fetch

--| Saves the write, all of it or none: `Err` is the constraint that
--| refused it, and then nothing of it was saved. Outside a transaction it
--| is a transaction of its own.
--|
--| On a real database it fails when others were in its way on every try.
--| To say instead that the caller may ask again, save it in a transaction
--| with a `busy`, which costs one exchange with the server more at most:
--| `Sql.transaction (busy := Http.busy) (() => write.save)`
--| ([`Sql.transaction`]).
@[shared.write "the database"]
def Sql.Write.save (write: Sql.Write db): {Sql db, Fail} Result () Sql.Clash := (Sql.write write).orFail

--| Saves the add, all of it or none, and answers the number the database
--| made for the new row. Nothing is promised of the number but that no
--| row had it: run a test on the model both ways round, which make
--| different numbers ([`Sql.Way.gap`]). For a caller that may ask again
--| when others were in its way on every try, see [`Sql.Write.save`].
@[shared.write "the database"]
def Sql.Add.save (add: Sql.Add db): {Sql db, Fail} Result Nat Sql.Clash := (Sql.add add).orFail

--| How far above the rows' numbers the model makes a new one, when `way`
--| doesn't say which: a different number each way round, so a test that
--| names a number passes one way and not the other.
def Sql.Way.gap (way: Sql.Way): Nat := if way.reversed then 1 else 0

--| The number the model makes for an add in `state`: the first of the
--| way's `numbers` that no row has, or one above every row's.
-- `find`, not a `match`: `cases` splits every `match` it meets in a
-- hypothesis, and one here made a proof about two adds run out of steps.
def Sql.Way.number (way: Sql.Way) (add: Sql.Add db) (state: db): Nat :=
  (way.numbers.find (add.fresh state)).getOr (add.above state + way.gap)

--| What the model answers an add in `state`: one of the outcomes a
--| database may give ([`Sql.Add.onModelSaved`]), and for every such
--| outcome there is a way that gives it ([`Sql.Add.onModelEvery`]). A
--| proof about a handler that saves an add splits on this: `match ran:
--| add.onModel way state with`; for the next add the way is `way.next`.
def Sql.Add.onModel (add: Sql.Add db) (way: Sql.Way) (state: db): Result (Nat, db) Sql.Clash :=
  add.numbered (way.number add state) state

--| [`Sql.transaction`] given what it marks its edges with. A program has
--| no [`Sql.Closed`] to call it with; it is here for theorems, which meet
--| it through [`Sql.Closed.aroundIs`].
def Sql.transactionWith (closed: Sql.Closed)
    (busy: Text → {Fail} r := why => Fail.fail why) (body: () → {Sql db, Fail, Throw r} a):
    {Sql db, Fail, Throw r} a :=
  (match Sql.mark (Begin closed) with
    | Ok _ => ()
    | Err fault =>
      -- `busy` first: with none given nothing then hangs on `fault.busy`, which a proof doesn't know.
      match Fail.toResult (() => busy fault.why) with
        | Ok refusal => if fault.busy then Throw.throw refusal else Fail.fail fault.why
        | Err _ => Fail.fail fault.why)
  match Fail.toResult (() => Throw.toResult body) with
    | Ok (Ok value) =>
      (Sql.mark (Commit closed)).mapError (.why) |> .orFail
      value
    | Ok (Err refusal) =>
      (Sql.mark (TakeBack closed)).mapError (.why) |> .orFail
      Throw.throw refusal
    | Err why =>
      let _ := Sql.mark (TakeBack closed)
      Fail.fail why

--| [`Sql.transaction`], where a [`Sql.Closed`] can be made.
def Sql.Closed.around (busy: Text → {Fail} r := why => Fail.fail why) (body: () → {Sql db, Fail, Throw r} a):
    {Sql db, Fail, Throw r} a :=
  Sql.transactionWith Sql.Closed.Token (busy := busy) body

--| Every transaction is [`Sql.transactionWith`] one [`Sql.Closed`]: how a
--| theorem about a handler with a transaction in it gets at what the
--| transaction does. The model never looks at the `Sql.Closed`, so the
--| handler computes once the goal is rewritten with this:
--| `match Sql.Closed.aroundIs with | Witness closed same => rewrite same then …`.
theorem Sql.Closed.aroundIs: ∃ (closed: Sql.Closed) => ∀ [db r a: Type] [busy: Text → {Fail} r] (body: ()
      → {Sql db, Fail, Throw r} a) => Sql.Closed.around (busy := busy) body
      = Sql.transactionWith closed (busy := busy) body :=
  Witness Sql.Closed.Token (body => byComputing)

--| Runs `body` as one transaction: what it saved is kept when it returns,
--| and taken back when it throws or fails, the refusal or failure then
--| going on to the caller. Only the database, `Fail` and the body's own
--| `Throw` may happen inside, so a body can be run again from its start
--| with nothing done twice outside the database; a real database's
--| handler does so when the transaction meets another
--| (docs/reviews/serializable-rerun.md). A theorem about a body may
--| therefore take it to have run alone.
--|
--| A transaction inside another joins it: its refusal takes back only
--| its own writes.
--|
--| **A body that refuses nothing**, in a program with nobody to refuse, such
--| as one that works through a queue, leaves the type of the refusal open:
--| `def claim (id: Nat): {Sql Shop, Fail, Throw r} Option Job := Sql.transaction (() => …)`.
--| Such a function fits a caller that refuses with any type, and the laws of
--| [`Sql.Steps`] are about it as they are about a handler. Where the program
--| has done with refusals, [`Throw.never`] takes the `Throw` away:
--| `Fail.toResult (() => Throw.never (() => round ()))`. Round one
--| transaction it gives a function that is `{Sql Shop, Fail}`, and then
--| [`Sql.Steps.never`] is the law. Leave `busy` out: the `Fail` that it then
--| is, is for the next round to try again.
--|
--| Without one, another request may change the database between a read and
--| the write that rests on it. The warning `L-SPLIT-TRANSACTION` names the
--| definitions where it sees that.
--|
--| On a real database it fails, with `Fail`, when the database breaks
--| under it: then nothing of it was saved, unless the failure says that
--| nobody knows (the connection was lost while it was being committed).
--|
--| **`busy`** makes what is thrown when the tries have run out, the last of
--| them at a conflict with another transaction: a refusal of the body's own
--| type, from the reason. A service answers a 503 with
--| `Sql.transaction (busy := Http.busy) (() => …)` ([`Http.busy`]), and
--| the caller may ask again: nothing was saved. The reason is for the log
--| and not for the client, as `Http.busy` has it. Left out, that is a `Fail`
--| like any other. Every other failure is a `Fail` with `busy` too, for
--| asking again may never help. The model never meets another transaction,
--| so [`Sql.keeps`] and its proofs are the same with `busy`;
--| [`Sql.keepsThroughFailures`] looks at both endings
--| ([`Sql.Way`]'s `busy`). Of a transaction inside another only the
--| outer one's `busy` counts.
@[shared.whole "the database"]
def Sql.transaction (busy: Text → {Fail} r := why => Fail.fail why) (body: () → {Sql db, Fail, Throw r} a):
    {Sql db, Fail, Throw r} a :=
  Sql.Closed.around (busy := busy) body

--| The model as [`Sql.onModel`] holds it: the state now, the state to go
--| back to for each transaction that is open (innermost first), and the
--| way round it answers.
type Sql.World (db: Type) = { now: db, kept: List db, way: Sql.Way }

--| The world after a transaction's edge. A `Commit` or `TakeBack` with no
--| transaction open changes nothing, and nor does a `Spoil` (the
--| model's answers all read) or an `Unmeant`.
def Sql.World.marked (world: Sql.World db): (mark: Sql.Mark) → Sql.World db
  | Begin _ => { world | kept = [world.now, ..world.kept] }
  | Commit _ => { world | kept = world.kept.drop 1 }
  | TakeBack _ =>
    match world.kept with
      | [] => world
      | [before, ..rest] => { world | now = before, kept = rest }
  | Spoil _ => world
  | Unmeant _ => world

--| Answers `prog` from the model, starting at `start`: the state left,
--| then the result. A read is its meaning on the state now, arranged
--| `way` round; a write is its `apply`, and a refused one changes
--| nothing; a transaction that throws or fails leaves the state it began
--| with. The model never meets a conflict and is never down, so a test
--| on it doesn't see a transaction run twice or a database's `Fail`.
--|
--| Nobody else uses the model: what one operation left, the next one
--| finds. A real database promises that only inside a
--| [`Sql.transaction`]. So what is proved here of a `prog` that is one
--| operation or one transaction is true of a real database too, and what
--| is proved of one that does several things apart may not be:
--| [`Sql.keeps`] is the statement for a rule about any `prog`.
--|
--| Nor is what is proved here of a `prog` that fetches a [`Sql.Checked`],
--| in one transaction or not. The model fails at a text with no meaning,
--| where a database answers and `prog` goes on to do things the theorem
--| never looked at. Nothing here refuses such a theorem; [`Sql.keeps`]
--| does.
def Sql.onModel (start: db) (way: Sql.Way) (prog: () → {Sql db | e} a): {e} (db, a) :=
  let go: Sql.World db → {e} (db, a) :=
    handle prog() with
      | return result => world => (world.now, result)
      | Sql.ask statement, resume => world => resume (Known world.now world.way) { world | way = world.way.asked }
      | Sql.write write, resume => world =>
        match write.apply world.now with
          | Ok after => resume (Ok (Ok ())) { world | now = after }
          | Err clash => resume (Ok (Err clash)) world
      | Sql.add add, resume => world =>
        match add.onModel world.way world.now with
          | Ok saved => resume (Ok (Ok saved.fst)) { world | now = saved.snd, way = world.way.next }
          | Err clash => resume (Ok (Err clash)) { world | way = world.way.next }
      | Sql.mark mark, resume => world => resume (Ok ()) (world.marked mark)
  go { now = start, kept = [], way }

--| What a mark is listed as by [`Sql.recording`]. An `Unmeant` isn't
--| listed: no database is sent anything for it.
def Sql.Mark.words: (mark: Sql.Mark) → List Text
  | Begin _ => ["begin"]
  | Commit _ => ["commit"]
  | TakeBack _ => ["take back"]
  | Spoil _ => ["spoil"]
  | Unmeant _ => []

--| Passes every operation on to the handler outside, and lists what was
--| sent, in order: each statement's text, and `begin`, `commit` or
--| `take back` for a transaction's edges (and `spoil` after an answer that
--| didn't read, which the model never gives). For a test of what a handler
--| sends: `(Sql.onModel depot Kept (() => Sql.recording work)).snd.fst`.
def Sql.recording (prog: () → {Sql db | e} a): {Sql db | e} (List Text, a) :=
  let go: List Text → {Sql db | e} (List Text, a) :=
    handle prog() with
      | return result => sent => (sent, result)
      | Sql.ask statement, resume => sent => resume (Sql.ask statement) (sent ++ [statement.text])
      | Sql.write write, resume => sent => resume (Sql.write write) (sent ++ write.steps.map (.statement.text))
      | Sql.add add, resume => sent =>
        let answer := Sql.add add
        let after := match answer with
          | Ok (Ok key) => add.rest key
          | _ => []
        resume answer (sent ++ (add.before ++ add.steps ++ after).map (.statement.text))
      | Sql.mark mark, resume => sent => resume (Sql.mark mark) (sent ++ mark.words)
  go []
