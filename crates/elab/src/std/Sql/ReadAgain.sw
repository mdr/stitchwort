-- A handler that reads one row twice: two reads that find at most one row
-- (Sql/FindsOne.sw) agree, of one state and with writes of other tables in
-- between.
namespace Sql

--| **Two reads of one row of a state agree**, whichever way each is answered, in
--| a state whose table is [`Sql.Table.Keyed`]: a database has at most one such
--| row, and a rule about the model says so with `keyed`. For a handler that reads
--| it twice in one transaction,
--|
--|     rewrite Bookings.table.firstByKey (bookingById id) way.asked way keyed
--|
--| makes the second read the first. The query is by the table's key, by a
--| `.withUnique` column or by all of a `.withUniqueAll` group
--| ([`Sql.Table.FindsOne`]), which is found by computing. Two reads that may find
--| several rows have no such law: a database may give those in two orders.
--| Where the first read's answer is in scope, [`Sql.Table.readAgain`] is shorter.
theorem Sql.Table.firstByKey ∀ [auto eq: DecEq row] [state: db] (table: Sql.Table db row) (query: Sql.Query db row)
    (way other: Sql.Way) (keyed: table.Keyed state)
    [auto finds: Sql.Table.FindsOne db row table state (query.rows state)]:
    query.first.means way state = query.first.means other state :=
  query.firstSame way other state (Sql.Table.foundOne keyed finds)

--| **A row read again is what it was**, when nothing was written to its table
--| since: `found` says what the first read gave, a row or `None`, and any later
--| read by the same query gives the same. Below the first read of a handler that
--| reads the row twice in one transaction,
--|
--|     match found: (bookingById id).first.means way building with
--|       | None => …
--|       | Some booking => rewrite Sql.Table.readAgain keyed found then …
--|
--| makes the second read `Some booking`: no arm is left for another row or for
--| none. For `cases`, state it of the two reads, with `byComputing` for `found`,
--| and name them:
--|
--|     let twice: again = first := Sql.Table.readAgain keyed byComputing
--|     … cases first, again
--|
--| The query is one that finds at most one row ([`Sql.Table.FindsOne`]), and all
--| of these are used as above:
--|
--|     Guests.table.all |> .whereIs .id id                          -- the key
--|     Guests.table.all |> .whereIs .email email                    -- `.withUnique .email`
--|     Seats.table.all |> .whereIs .row row |> .whereIs .seat seat  -- `.withUniqueAll (.row, .seat)`
--|
--| That is found by computing; for a table that isn't written out, give it:
--| `[finds := table.findsOneByKey of key isKey]`.
--|
--| `before` and `after` are the rows that the two reads mean, so `found` is
--| `query.first.means way state = answer` as it computes. That they are the same
--| rows is found by computing, where a write between the reads was of another
--| table. Where only a proof says so, have it in scope, `let same:
--| after.bookings = building.bookings := …`, and it is found there. A write of
--| the table itself, of whichever row, isn't covered.
theorem Sql.Table.readAgain ∀ [auto eq: DecEq row] [table: Sql.Table db row] [state: db] [way other: Sql.Way]
    [before after: List row] [answer: Option row] (keyed: table.Keyed state)
    (found: (way.arrange before).head = answer)
    [auto finds: Sql.Table.FindsOne db row table state before]
    [auto unchanged: Sql.Table.SameRows row after before]:
    (other.arrange after).head = answer :=
  let query: Sql.Query db row := { table.all | rows = _ => before }
  calc (other.arrange after).head
    _ = (other.arrange before).head := rewrite unchanged.is
    _ = (way.arrange before).head := query.firstSame other way state (Sql.Table.foundOne keyed finds)
    _ = answer := found
