-- What a total comes to, as a sum over a list, and what a saved write does to
-- that sum. None of it mentions the order rows are read in, which a total
-- doesn't depend on.

--| What `sumOrZero` of a column comes to over these rows: the sum of the
--| column's numbers, a null counting as 0.
theorem Sql.Expr.sumOrZeroIs ∀ [auto numeric: Sql.Numeric a] (expr: Sql.Expr row a) (rows: List row):
    expr.sumOrZero.of rows = rows.sumBy (r => (numeric.amount (expr.column.get r)).getOr 0) :=
  Int.sumFilterMap (numeric.amount ∘ expr.column.get) rows

--| `sum` answers what `sumOrZero` does, when it answers a number.
theorem Sql.Expr.sumIs ∀ [auto numeric: Sql.Numeric a] (expr: Sql.Expr row a) (rows: List row) (sum: Int)
    (found: expr.sum.of rows = Some sum):
    sum = expr.sumOrZero.of rows :=
  match its: expr.amounts rows with | [first, ..rest] => (Option.someInjective found).flipped

--| `sum` answers `None` only when there is no number to add up: every one of
--| the rows has a null there, or there are no rows.
theorem Sql.Expr.sumNone ∀ [auto numeric: Sql.Numeric a] (expr: Sql.Expr row a) (rows: List row)
    (none: expr.sum.of rows = None):
    ∀ (r ∈ rows) => numeric.amount (expr.column.get r) = None :=
  r member =>
    match its: expr.amounts rows with
      | [] =>
        match amount: numeric.amount (expr.column.get r) with
          | None => byComputing
          | Some n =>
            let there: n ∈ expr.amounts rows := (List.memFilterMap _ _ _).backward (r, member, amount)
            Void.impossible (rewrite its at there then there)

--| `least` answers `None` only when no row has a value there. What it is when it
--| answers one is [`Sql.Expr.leastSound`].
theorem Sql.Expr.leastNone ∀ [auto extremal: Sql.Extremal a b] [auto ordered: Ord b] [auto plain: Sql.Plain b]
    (expr: Sql.Expr row a) (rows: List row)
    (none: expr.least.of rows = None):
    ∀ (r ∈ rows) => extremal.present (expr.column.get r) = None :=
  r member =>
    match value: extremal.present (expr.column.get r) with
      | None => byComputing
      | Some x => Void.impossible (List.minimumNone _ none x ((List.memFilterMap _ _ _).backward (r, member, value)))

--| `greatest` answers `None` only when no row has a value there. What it is when
--| it answers one is [`Sql.Expr.greatestSound`].
theorem Sql.Expr.greatestNone ∀ [auto extremal: Sql.Extremal a b] [auto ordered: Ord b] [auto plain: Sql.Plain b]
    (expr: Sql.Expr row a) (rows: List row)
    (none: expr.greatest.of rows = None):
    ∀ (r ∈ rows) => extremal.present (expr.column.get r) = None :=
  r member =>
    match value: extremal.present (expr.column.get r) with
      | None => byComputing
      | Some x => Void.impossible (List.maximumNone _ none x ((List.memFilterMap _ _ _).backward (r, member, value)))

--| A query's `sumOrZero` of a column of numbers is `sumBy` of the field over the
--| query's rows.
theorem Sql.Query.sumIs ∀ (query: Sql.Query db row) (of: FieldOf row Nat) (state: db):
    (query.total (Sql.the of).sumOrZero).value state = ((query.rows state).sumBy of.get).toInt :=
  rewrite Int.toIntSumBy of.get (query.rows state) then Sql.Expr.sumOrZeroIs (Sql.the of) (query.rows state)

--| The sum of a column over the rows a condition keeps is a sum over all the
--| rows, the others counting 0. `plain` is the condition as a plain test and
--| `same` that the two agree; for `.whereIs` there is [`Sql.Query.sumWhereIs`],
--| which asks for neither.
theorem Sql.Query.sumWhere ∀ (query: Sql.Query db row) (condition: Sql.Condition row) (plain: row → Bool)
    (of: FieldOf row Nat) (state: db)
    (same: ∀ (r: row) => condition.holds r = plain r):
    ((query.whereThat condition).total (Sql.the of).sumOrZero).value state
      = ((query.rows state).sumBy (r => if plain r then of.get r else 0)).toInt :=
  rewrite (query.whereThat condition).sumIs of state,
      query.whereMeans condition plain same state,
      List.sumByFilter (query.rows state) of.get plain

--| How many rows a condition keeps, as a sum over all the rows: 1 for each it
--| keeps. So the laws about how a sum changes serve a count too.
theorem Sql.Query.countWhere ∀ (query: Sql.Query db row) (condition: Sql.Condition row) (plain: row → Bool) (state: db)
    (same: ∀ (r: row) => condition.holds r = plain r):
    ((query.whereThat condition).total Sql.count).value state
      = (query.rows state).sumBy (r => if plain r then 1 else 0) :=
  calc ((query.whereThat condition).rows state).length
    _ = ((query.rows state).filter plain).length := rewrite query.whereMeans condition plain same state
    _ = ((query.rows state).filter plain).sumBy (r => 1) := (List.sumByOne _).flipped
    _ = (query.rows state).sumBy (r => if plain r then 1 else 0) := List.sumByFilter (query.rows state) (r => 1) plain

--| `.where of (Sql.is x)` keeps a row just when its field equals `x`.
theorem Sql.Test.isHolds ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] [x: a] (of: FieldOf row a) (r: row)
    [auto present: (stored.write x).isNull = False]:
    ((Sql.is x).on of).holds r = (of.get r == x) :=
  match same: of.get r == x with
    | True => Sql.isFinds of r (DecEq.sound same) [present := present]
    | False =>
      match (stored.write (of.get r)).isNull || (stored.write x).isNull with
        | True => byComputing
        | False => byComputing

--| What the database answers for the sum of a column over the rows with one
--| value in a field: `sumBy` over all the rows, the others counting 0. It is the
--| step from the number a handler reads to the one a rule is written with:
--|
--|     -- … the program's own `Hold`, `Theatre` and `Holds`
--|     def seatsFor (show: Nat) (hold: Hold): Nat := if hold.show == show then hold.seats else 0
--|
--|     theorem takenIs ∀ (show: Nat) (theatre: Theatre):
--|         ((Holds.table.all.whereIs .show show).total (Sql.the .seats).sumOrZero).value theatre
--|           = (theatre.holds.sumBy (seatsFor show)).toInt :=
--|       Holds.table.all.sumWhereIs .show show .seats theatre
--|
--| How that `sumBy` changes under a write is [`Sql.Table.addSum`],
--| [`Sql.Table.setSum`], [`Sql.Table.changeSum`], [`Sql.Table.deleteSum`] and
--| [`Sql.Table.deleteSumLe`], or, once `savedIs` has put the write in the goal,
--| [`List.sumByFrom`], [`List.sumByMapIfSame`] and [`List.sumByFilterLe`].
theorem Sql.Query.sumWhereIs ∀ [auto stored: Sql.Stored k] [auto eq: DecEq k] (query: Sql.Query db row)
    (key: FieldOf row k) (x: k) (of: FieldOf row Nat) (state: db)
    [auto present: (stored.write x).isNull = False]:
    ((query.whereIs key x).total (Sql.the of).sumOrZero).value state
      = ((query.rows state).sumBy (r => if key.get r == x then of.get r else 0)).toInt :=
  Sql.Query.sumWhere query ((Sql.is x).on key) (r => key.get r == x) of state (r =>
    Sql.Test.isHolds key r [present := present])

--| How many rows have one value in a field, as a sum over all the rows: 1 for
--| each that has it.
theorem Sql.Query.countWhereIs ∀ [auto stored: Sql.Stored k] [auto eq: DecEq k] (query: Sql.Query db row)
    (key: FieldOf row k) (x: k) (state: db)
    [auto present: (stored.write x).isNull = False]:
    ((query.whereIs key x).total Sql.count).value state
      = (query.rows state).sumBy (r => if key.get r == x then 1 else 0) :=
  Sql.Query.countWhere query ((Sql.is x).on key) (r => key.get r == x) state (r =>
    Sql.Test.isHolds key r [present := present])

--| How many rows pass every one of the tests, as a sum over all the rows: 1
--| for each that does, `f` saying which.
theorem Sql.passingCount ∀ (rows: List row) (tests: List (row → Bool)) (f: row → Nat)
    (each: ∀ (r: row) => (if tests.all (asked => asked r) then 1 else 0) = f r):
    (Sql.passing rows tests).length = rows.sumBy f :=
  match tests with
    | [] => rewrite <- List.sumByOne rows then List.sumByCong rows (r => 1) f each
    | [asked, ..rest] =>
      let left :=
        Sql.passingCount (rows.filter asked) rest (r => if rest.all (next => next r) then 1 else 0) (r => byComputing)
      rewrite List.sumByFilter at left then Eq.trans left (List.sumByCong rows _ f (r => rewrite <- each r then cases))

--| What a query with any number of conditions counts, as a sum over the
--| table's rows: `f` is the rule's own function, 1 for a row that counts and
--| 0 for another, and `each` that the conditions say the same of every row,
--| which is mostly `cases`. The query need not be written again: `_` is
--| read from the goal.
--|
--|     import Std (Bool, List, Nat, Sql)
--|
--|     @[sql]
--|     type Loan = { id: Nat, reader: Nat, back: Bool }
--|
--|     type Library = { loans: List Loan }
--|
--|     def Loans.table: Sql.Table Library Loan := Sql.table .loans (key := .id)
--|
--|     def howManyOut (reader: Nat): Sql.One Library Nat :=
--|       Loans.table.all |> .whereIs .reader reader |> .whereIs .back False |> .total Sql.count
--|
--|     def isOut (reader: Nat) (loan: Loan): Nat := if loan.reader == reader && !loan.back then 1 else 0
--|
--|     theorem howManyOutIs ∀ (reader: Nat) (library: Library):
--|         (howManyOut reader).value library = library.loans.sumBy (isOut reader) :=
--|       Sql.Query.countWhereAll _ (isOut reader) library (loan => cases)
--|
--| For one condition on top of a query there is [`Sql.Query.countWhere`].
theorem Sql.Query.countWhereAll ∀ [rows: List row] (query: Sql.Query db row) (f: row → Nat) (state: db)
    [auto narrows: Sql.Narrows row (query.rows state) (Sql.passing rows (query.tests state))]
    (each: ∀ (r: row) => (if (query.tests state).all (asked => asked r) then 1 else 0) = f r):
    (query.total Sql.count).value state = rows.sumBy f :=
  let counted: (query.rows state).length = rows.sumBy f :=
    rewrite narrows.same then Sql.passingCount rows (query.tests state) f each
  counted

--| Rows fetched add up to the same whatever order they came in: `f` over any
--| answer a database may give to a query is `f` over the query's rows. The model's
--| own answer is one, by [`Sql.Query.fetchAllowed`].
theorem Sql.Query.allowedSum ∀ [auto eq: DecEq row] [auto add: Add b] [state: db] [answer: List row]
    (query: Sql.Query db row) (f: row → b) (allowed: query.Allows state answer):
    answer.sumBy f = (query.rows state).sumBy f :=
  List.sumByPerm _ _ allowed f

--| In rows a unique rule holds of, those a test picks are one row alone, when
--| the test picks that row and any it picks would clash with it.
theorem Sql.Unique.onlyRow ∀ (unique: Sql.Unique row) (rows: List row) (which: row → Bool) (r: row)
    (kept: unique.kept rows = True)
    (member: r ∈ rows)
    (finds: which r = True)
    (alike: ∀ (other: row) => which other = True → unique.clash r other = True):
    rows.filter which = [r] :=
  match rows with
    | [head, ..rest] =>
      match noClash: rest.any (unique.clash head), keptRest: unique.kept rest with
        | False, True =>
          let apart := (List.anyReadsFalse rest (unique.clash head)).forward noClash
          match member with
            | Inl isHead =>
              let none: rest.filter which = [] := List.filterNone which rest (other inRest =>
                match also: which other with
                  | False => byComputing
                  | True =>
                    Void.impossible
                      (Bool.falseNotTrue
                        (Eq.trans (apart other inRest).flipped (rewrite isHead then alike other also))))
              rewrite isHead, finds, none
            | Inr later =>
              match also: which head with
                | True =>
                  Void.impossible
                    (Bool.falseNotTrue (Eq.trans (apart r later).flipped (unique.clashFlip r head (alike head also))))
                | False => unique.onlyRow rest which r keptRest later finds alike

--| The rows with a row's key are that row alone. `isKey`, that the column is the
--| table's key, is `byComputing` for a table written out.
theorem Sql.Table.onlyRow ∀ [auto stored: Sql.Stored k] [auto eq: DecEq k] [state: db] [r: row] [x: k]
    (table: Sql.Table db row) (of: FieldOf row k) (keyed: table.Keyed state)
    (member: r ∈ table.rows state)
    (its: of.get r = x)
    (isKey: table.key = Sql.unique of)
    [auto present: (stored.write x).isNull = False]:
    (table.rows state).filter ((Sql.is x).on of).holds = [r] :=
  let kept: (Sql.unique of).kept (table.rows state) = True := match key: table.key.kept (table.rows state) with
    | True => rewrite <- isKey then key
  (Sql.unique of).onlyRow
    (table.rows state) _
    r
    kept
    member
    (Sql.isFinds of r its [present := present])
    (other passes =>
      (Sql.unique of).clashOfSame r other
        (rewrite its, present)
        (Eq.cong (x => [stored.write x]) (Eq.trans its (Sql.isSound of x other passes).flipped)))

--| A sum over the table is the sum over the others and the part of this one,
--| the row whose key is `x`. The others are written as the rule's function
--| with 0 for this row, which is what a query with `(Sql.is x).not` on the
--| key counts ([`Sql.Query.countWhereAll`]).
--|
--|     import Std (List, Nat, Sql, byComputing)
--|
--|     @[sql]
--|     type Seat = { id: Nat, row: Nat }
--|
--|     type Theatre = { seats: List Seat }
--|
--|     def Seats.table: Sql.Table Theatre Seat := Sql.table .seats (key := .id)
--|
--|     def inRow (row: Nat) (seat: Seat): Nat := if seat.row == row then 1 else 0
--|
--|     theorem othersAndThis ∀ (theatre: Theatre) (seat: Seat) (row: Nat)
--|         (keyed: Seats.table.Keyed theatre)
--|         (there: seat ∈ theatre.seats):
--|         theatre.seats.sumBy (other => if other.id == seat.id then 0 else inRow row other) + inRow row seat
--|           = theatre.seats.sumBy (inRow row) :=
--|       Seats.table.othersSum .id (inRow row) keyed there byComputing byComputing
theorem Sql.Table.othersSum ∀ [auto stored: Sql.Stored k] [auto eq: DecEq k] [state: db] [r: row] [x: k]
    (table: Sql.Table db row) (of: FieldOf row k) (f: row → Nat) (keyed: table.Keyed state)
    (member: r ∈ table.rows state)
    (its: of.get r = x)
    (isKey: table.key = Sql.unique of)
    [auto present: (stored.write x).isNull = False]:
    (table.rows state).sumBy (other => if of.get other == x then 0 else f other) + f r = (table.rows state).sumBy f :=
  let which := ((Sql.is x).on of).holds
  let split := List.sumByFilterSplit (table.rows state) which f
  let others := List.sumByFilter (table.rows state) f (other => !(which other))
  let same :=
    List.sumByCong
      (table.rows state)
      (other => if !(which other) then f other else 0)
      (other => if of.get other == x then 0 else f other)
      (other => rewrite Sql.Test.isHolds of other [present := present] then cases)
  rewrite table.onlyRow of keyed member its isKey [present := present] at split then arithmetic

--| The row a saved `add` leaves in the table: `make`'s, with the number the
--| database made in its column.
def Sql.Table.added (table: Sql.Table db row) (make: Nat → row) (key: Nat): row := match table.made with
  | Some column => column.put (make 0) key
  | None => make key

--| What an add does to a sum over the table: the new row's part is added. `f` is
--| what is added up, as `(seatsFor show)` in [`Sql.Query.sumWhereIs`]; with 1
--| for each row counted it is a count.
theorem Sql.Table.addSum ∀ [state after: db] [make: Nat → row] [key: Nat] (table: Sql.Table db row)
    (f: row → Nat) (saved: (table.add make).Allows state (Ok (key, after))):
    (table.rows after).sumBy f = f (table.added make key) + (table.rows state).sumBy f :=
  match made: table.made with
    | Some column =>
      let rows := ({ table, column }: Sql.Made db row).insertRows make state after key saved
      rewrite rows then List.sumByCons (table.rows state) _ f
    | None => cases

--| What an `insert` does to a sum over the table: the new row's part is added.
theorem Sql.Table.insertSum ∀ [state after: db] [new: row] (table: Sql.Table db row) (f: row → Nat)
    (saved: (table.insert new).apply state = Ok after):
    (table.rows after).sumBy f = f new + (table.rows state).sumBy f :=
  rewrite table.insertRows state after new saved then List.sumByCons (table.rows state) new f

--| What a `set` of one row by its key does to a sum over the table: the row's
--| part before goes, and its part after takes its place. It is said without
--| taking away, which `Nat` can't always do, and `arithmetic` reads it.
theorem Sql.Table.setSum ∀ [auto stored: Sql.Stored k] [auto eq: DecEq k] [state after: db] [r: row] [x: k]
    [changes: List (Sql.Change row)] (table: Sql.Table db row) (of: FieldOf row k)
    (f: row → Nat) (keyed: table.Keyed state)
    (member: r ∈ table.rows state)
    (its: of.get r = x)
    (isKey: table.key = Sql.unique of)
    (saved: (table.set changes of (Sql.is x)).apply state = Ok after)
    [auto present: (stored.write x).isNull = False]:
    (table.rows after).sumBy f + f r = (table.rows state).sumBy f + f (Sql.Change.all changes r) :=
  let which := ((Sql.is x).on of).holds
  let changed := List.sumByMapIf (table.rows state) which (Sql.Change.all changes) f
  let one := table.onlyRow of keyed member its isKey [present := present]
  let rows: table.rows after = (table.rows state).map (r => if which r then Sql.Change.all changes r else r) :=
    rewrite (table.setSaved state after changes ((Sql.is x).on of) saved).left then table.stored state _
  rewrite rows then (rewrite one at changed then changed)

--| A `set` that leaves each row's part as it was leaves the sum, whichever rows
--| it is of: seats added up over all the bookings, when some of them move to
--| another coach.
--|
--|     Bookings.table.setSumSame .seats done (booking there => byComputing)
--|
--| `done` says that the `set` was saved, and which it was. It comes before
--| `same`, which is about what the `set` changes.
theorem Sql.Table.setSumSame ∀ [state after: db] [changes: List (Sql.Change row)] [of: FieldOf row a]
    [check: Sql.Test a] (table: Sql.Table db row) (f: row → Nat)
    (saved: (table.set changes of check).apply state = Ok after)
    (same: ∀ (r ∈ table.rows state) => f (Sql.Change.all changes r) = f r):
    (table.rows after).sumBy f = (table.rows state).sumBy f :=
  let which := (check.on of).holds
  let rows: table.rows after = (table.rows state).map (r => if which r then Sql.Change.all changes r else r) :=
    rewrite (table.setSaved state after changes (check.on of) saved).left then table.stored state _
  rewrite rows then List.sumByMapIfSame (table.rows state) which (Sql.Change.all changes) f same

--| What a `setThat` does to a sum over the table, whichever rows the
--| condition holds of, one, many or none: their parts before go, and their
--| parts after take their place. A `set` by a field that isn't the key is one
--| too, of `check.on of`. For one row by its key there is
--| [`Sql.Table.setSum`], which needs no `filter`.
--|
--|     import Std (Bool, List, Nat, Result, Sql, byComputing)
--|
--|     @[sql]
--|     type Ticket = { id: Nat, order: Nat, used: Bool }
--|
--|     type Fair = { tickets: List Ticket }
--|
--|     def Tickets.table: Sql.Table Fair Ticket := Sql.table .tickets (key := .id)
--|
--|     def useOrder (order: Nat): Sql.Write Fair := Tickets.table.set [Sql.to .used True] .order (Sql.is order)
--|
--|     def unused (ticket: Ticket): Nat := if ticket.used then 0 else 1
--|
--|     def used (ticket: Ticket): Ticket := { ticket | used = True }
--|
--|     theorem useOrderTakes ∀ (order: Nat) (fair after: Fair)
--|         (done: (useOrder order).apply fair = Ok after):
--|         after.tickets.sumBy unused + (fair.tickets.filter ((Sql.is order).on .order).holds).sumBy unused
--|           = fair.tickets.sumBy unused :=
--|       let changed := Tickets.table.setThatSum ((Sql.is order).on .order) unused done
--|       arithmetic [List.sumByZeroIntro _ (ticket => unused (used ticket)) (_ _ => byComputing)]
theorem Sql.Table.setThatSum ∀ [state after: db] [changes: List (Sql.Change row)] (table: Sql.Table db row)
    (condition: Sql.Condition row) (f: row → Nat)
    (saved: (table.setThat changes condition).apply state = Ok after):
    (table.rows after).sumBy f + ((table.rows state).filter condition.holds).sumBy f
      = (table.rows state).sumBy f
        + ((table.rows state).filter condition.holds).sumBy (r => f (Sql.Change.all changes r)) :=
  let rows: table.rows after
    = (table.rows state).map (r => if condition.holds r then Sql.Change.all changes r else r) :=
    rewrite (table.setSaved state after changes condition saved).left then table.stored state _
  rewrite rows then List.sumByMapIf (table.rows state) condition.holds (Sql.Change.all changes) f

--| [`Sql.Table.setThatSum`] of a `setExisting`, by whichever field its rows
--| are chosen: their parts of the sum before go, and their parts after take
--| their place. For one row by its key, [`Sql.Table.setExistingSaved`] gives
--| [`Sql.Table.setSum`] the `set` that it asks for.
--|
--|     import Std (List, Nat, Result, Sql, byComputing)
--|
--|     @[sql]
--|     type Parcel = { id: Nat, van: Nat, waits: Nat }
--|
--|     type Yard = { parcels: List Parcel }
--|
--|     def Parcels.table: Sql.Table Yard Parcel := Sql.table .parcels (key := .id)
--|
--|     def sendOff (van: Nat): Sql.Write Yard := Parcels.table.setExisting [Sql.to .waits 0] .van (Sql.is van)
--|
--|     def sent (parcel: Parcel): Parcel := { parcel | waits = 0 }
--|
--|     theorem noMoreWait ∀ (van: Nat) (yard after: Yard)
--|         (done: (sendOff van).apply yard = Ok after):
--|         after.parcels.sumBy .waits ≤ yard.parcels.sumBy .waits :=
--|       let changed := Parcels.table.setExistingThatSum ((Sql.is van).on .van) .waits done
--|       arithmetic [List.sumByZeroIntro _ (parcel => (sent parcel).waits) (_ _ => byComputing)]
theorem Sql.Table.setExistingThatSum ∀ [state after: db] [changes: List (Sql.Change row)] (table: Sql.Table db row)
    (condition: Sql.Condition row) (f: row → Nat)
    (saved: (table.setExistingThat changes condition).apply state = Ok after):
    (table.rows after).sumBy f + ((table.rows state).filter condition.holds).sumBy f
      = (table.rows state).sumBy f
        + ((table.rows state).filter condition.holds).sumBy (r => f (Sql.Change.all changes r)) :=
  table.setThatSum condition f (table.setExistingSaved state after changes condition saved).left

--| What a `change` does to a sum over the table, `r` being the row it writes
--| over: `r`'s part goes, and the new row's takes its place.
theorem Sql.Table.changeSum ∀ [state after: db] [r new: row] (table: Sql.Table db row)
    (f: row → Nat) (keyed: table.Keyed state)
    (member: r ∈ table.rows state)
    (sameKey: table.key.clash r new = True)
    (saved: (table.change new).apply state = Ok after):
    (table.rows after).sumBy f + f r = (table.rows state).sumBy f + f new :=
  let which := r => table.key.clash r new
  let changed := List.sumByMapIf (table.rows state) which (r => new) f
  let kept: table.key.kept (table.rows state) = True := match key: table.key.kept (table.rows state) with
    | True => byComputing
  let one := table.key.onlyRow (table.rows state) which r kept member sameKey (other also =>
    table.key.clashVia r other new sameKey also)
  let rows: table.rows after = (table.rows state).map (r => if which r then new else r) :=
    rewrite (table.changeSaved state after new saved).left then table.stored state _
  rewrite rows then (rewrite one at changed then changed)

--| What a `delete` of one row by its key does to a sum over the table: the row's
--| part goes.
theorem Sql.Table.deleteSum ∀ [auto stored: Sql.Stored k] [auto eq: DecEq k] [state after: db] [r: row] [x: k]
    (table: Sql.Table db row) (of: FieldOf row k) (f: row → Nat) (keyed: table.Keyed state)
    (member: r ∈ table.rows state)
    (its: of.get r = x)
    (isKey: table.key = Sql.unique of)
    (saved: (table.delete of (Sql.is x)).apply state = Ok after)
    [auto present: (stored.write x).isNull = False]:
    (table.rows after).sumBy f + f r = (table.rows state).sumBy f :=
  let which := ((Sql.is x).on of).holds
  let split := List.sumByFilterSplit (table.rows state) which f
  let one := table.onlyRow of keyed member its isKey [present := present]
  let rows: table.rows after = (table.rows state).filter (r => !(which r)) :=
    rewrite (table.deleteSaved state after ((Sql.is x).on of) saved).left then table.stored state _
  rewrite rows then (rewrite one at split then arithmetic)

--| What a `deleteThat` does to a sum over the table: the parts of the rows the
--| condition holds of go.
theorem Sql.Table.deleteThatSum ∀ [state after: db] (table: Sql.Table db row)
    (condition: Sql.Condition row) (f: row → Nat)
    (saved: (table.deleteThat condition).apply state = Ok after):
    (table.rows after).sumBy f + ((table.rows state).filter condition.holds).sumBy f = (table.rows state).sumBy f :=
  let split := List.sumByFilterSplit (table.rows state) condition.holds f
  let rows: table.rows after = (table.rows state).filter (r => !(condition.holds r)) :=
    rewrite (table.deleteSaved state after condition saved).left then table.stored state _
  rewrite rows then arithmetic

--| A `delete` makes no sum over the table larger, whichever rows it is of: often
--| all that a rule about a limit needs. The rows need not be told apart, so
--| nothing is asked of the key.
--|
--|     arithmetic [Bookings.table.deleteSumLe (seatsOn coach) done, before]
--|
--| `done` says that the `delete` was saved, and which it was.
theorem Sql.Table.deleteSumLe ∀ [state after: db] [of: FieldOf row a] [check: Sql.Test a]
    (table: Sql.Table db row) (f: row → Nat)
    (saved: (table.delete of check).apply state = Ok after):
    (table.rows after).sumBy f ≤ (table.rows state).sumBy f :=
  arithmetic [table.deleteThatSum (check.on of) f saved]

--| [`Sql.Table.deleteSumLe`] for a `deleteThat`.
theorem Sql.Table.deleteThatSumLe ∀ [state after: db] (table: Sql.Table db row)
    (condition: Sql.Condition row) (f: row → Nat)
    (saved: (table.deleteThat condition).apply state = Ok after):
    (table.rows after).sumBy f ≤ (table.rows state).sumBy f :=
  arithmetic [table.deleteThatSum condition f saved]
