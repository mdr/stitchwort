# L-SPLIT-TRANSACTION: A write that rests on a read, with a gap between them

A warning: the definition reads something others use too (a database, say), and then writes it because of what it read, and nothing makes the two one step. Another request may come in between. Two that both read "the room is free" then both book it, each answered as if all were well. No test on a model shows this, since there one request has the database to itself. Put the read and the write in one transaction, `Sql.transaction (() => …)`.

Where a call to another service has to come between the two, one transaction is impossible: a call can't be made inside one. Then read again in the transaction that writes, and write only if what was found still holds.

It looks through the functions the definition calls, in any namespace. A write rests on a read when it is given something worked out from it, when the read chose the branch it is in, or when it comes after a check that may have stopped (`Throw`, `Fail`) because of what it read.

Left alone: one write, or reads only; a write that does the same whatever was read; a transaction that reads for itself, whatever was read before it; a function given to one that runs it in the transaction that reads (`signedIn request (me => …)`); and a helper that its own namespace uses only inside a transaction.

A definition that nothing in its own namespace runs is for its callers to run in a transaction: a handler `drafted` in `Invoicing`, say, that `Service` runs as `signedIn request (drafted new)`, where `signedIn` opens the transaction. So the warning isn't at `drafted`, but in the namespace that runs it without a transaction, at the call, and says "`respond` runs `Invoicing.drafted`, which changes the database because of what it read there". It is put right in either place, as a transaction inside another joins it. An `@[allow]` above `drafted` speaks for all its callers. If nothing in the project runs `drafted`, there is no warning. A file on its own has no callers, and there it is at the definition.

Also left alone: a function that plays a handler on a model, as a test does (`Sql.onModel`, `Sql.mixed` and then `.ends`). What runs the handler there answers its reads and writes itself and can do nothing outside itself, so no database is read or written. The warning comes once, at the handler, or at the function that writes the handler out where it is played. What the model's run answers still rests on a real read it was given: a write of that is reported. If what runs it could reach a database, through `IO` say, the warning comes there too.

Left alone too: a check made before the server starts, which only decides whether it starts, is not a read that the requests' writes rest on. A `main` that says `if uncharged.any.fetch then Fail.fail "…"` and then `Http.serveWith` has no warning. Requests come any number of times after that check, so no transaction could hold it and their writes. What each handler reads and writes itself is still looked at. A write that `main` makes itself after the check is reported.

A value read before the server starts and used for a write in a handler is reported too, since it may have changed by the time a request comes. No transaction can hold both, so read it again in the handler, in the same transaction as the write. No caller could put that right, so the warning is always at the definition itself. If the value can't change while the program runs, such as a setting read once on purpose, say so with `@[allow]`, below.

The library marks what runs functions so with `@[shared.apart]`: `Http.serve` and `Http.serveWith`. Any other function that is given a write to run, such as one that tries it again until it succeeds, is run on the strength of the check before it, and the warning comes.

Some such writes are right: a constraint in the database refuses the bad ones, or the rule holds in whatever state the write finds. Then `@[allow "split-transaction"] -- why` silences the warning. `Sql.keeps` states such a rule, and a proof of it shows that the write is safe (`examples/accept/sql-keeps.sw`).

Not seen: what an earlier round of a loop read; a function kept in a record or a list and called from there; an interface's method; a write that rests on whether an earlier write was saved; two reads that should agree; a transaction that writes because of an earlier read and also reads something else. So silence is no proof.

A library says what is shared: `@[shared.read "the database"]` on the function its reads go through, `@[shared.write "the database"]` on those its writes do, and `@[shared.whole "the database"]` on the one that makes a computation one step. (`@[shared.apart]` is for the standard library only.)

```sw broken
import Std (Fail, List, Nat, Sql, Throw, Text)

@[sql]
type Booking = { room: Nat, guest: Text }

type Inn = { bookings: List Booking }

def Bookings.table: Sql.Table Inn Booking := Sql.table .bookings (key := .guest)

def book (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} () :=
  if (Bookings.table.all |> .whereIs (.room) room).any.fetch then Throw.throw "the room is taken"
  else
    match (Bookings.table.insert { room, guest }).save with
      | Ok _ => ()
      | Err _ => Throw.throw "that guest has a room"
```

```sw fixed
import Std (Fail, List, Nat, Sql, Throw, Text)

@[sql]
type Booking = { room: Nat, guest: Text }

type Inn = { bookings: List Booking }

def Bookings.table: Sql.Table Inn Booking := Sql.table .bookings (key := .guest)

def book (room: Nat) (guest: Text): {Sql Inn, Fail, Throw Text} () := Sql.transaction (() =>
  if (Bookings.table.all |> .whereIs (.room) room).any.fetch then Throw.throw "the room is taken"
  else
    match (Bookings.table.insert { room, guest }).save with
      | Ok _ => ()
      | Err _ => Throw.throw "that guest has a room")
```
