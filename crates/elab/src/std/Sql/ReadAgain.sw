-- A handler that reads one row twice, with nothing written to its table in
-- between: the two reads agree. Sql/AbilityLaws.sw has the law for two reads
-- of one state, `Sql.Table.firstByKey`.
namespace Sql

--| **A row read again by its key is what it was**, when nothing was written to
--| its table since: `found` says what the first read gave, a row or `None`, and
--| any later read of that key gives the same. Below the first read of a
--| handler that reads the row twice in one transaction,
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
--| `later` is the state at the second read. That its rows of the table are those
--| of `state` is found by computing, where a write was of another table. Where
--| only a proof says so, give it: `[unchanged := { is = same }]`. The table's
--| key is found by computing too. A write of the table itself, of whichever
--| row, isn't covered.
theorem Sql.Table.readAgain ∀ [auto stored: Sql.Stored k] [auto same: DecEq k] [auto eq: DecEq row]
    [table: Sql.Table db row] [of: FieldOf row k] [key: k] [way other: Sql.Way] [state later: db]
    [answer: Option row] (keyed: table.Keyed state)
    (found: (table.all.whereIs of key).first.means way state = answer)
    [auto isKey: Sql.Table.Same (Sql.Unique row) table.key (Sql.unique of)]
    [auto unchanged: Sql.Table.Same (List row) (table.rows later) (table.rows state)]
    [auto present: (stored.write key).isNull = False]:
    (table.all.whereIs of key).first.means other later = answer :=
  rewrite unchanged.is then Eq.trans (table.firstByKey of key other way state keyed isKey.is) found
