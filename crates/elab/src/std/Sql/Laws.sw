import Sql.Clash (Taken, Missing, StillUsed)

-- What an author may lean on, by name. Each is about the model; that a
-- database agrees with the model is tested, not proved
-- (docs/proposals/sql-library.md).

--| A row that passes `column.is x` holds `x` in that column.
theorem Sql.Column.isSound ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] (column: Sql.Column row a) (x: a) (r: row)
    (passes: (column.is x).holds r = True):
    column.get r = x :=
  match isNull: (stored.write (column.get r)).isNull || (stored.write x).isNull with
    | False =>
      match same: column.get r == x with
        | True => DecEq.sound same

--| A row passes the opposite of a condition only if it fails the
--| condition. The reverse is false: a row for which the condition is
--| unknown passes neither.
theorem Sql.Condition.notSound ∀ (condition: Sql.Condition row) (r: row)
    (passes: condition.not.holds r = True):
    condition.holds r = False :=
  match known: condition.truth r with | Some False => byComputing

--| A row passes `left.and right` exactly when it passes both.
theorem Sql.Condition.andHolds ∀ (left right: Sql.Condition row) (r: row):
    (left.and right).holds r = (left.holds r && right.holds r) :=
  match knownLeft: left.truth r with
    | None =>
      match knownRight: right.truth r with
        | None | Some True | Some False => byComputing
    | Some True =>
      match knownRight: right.truth r with
        | None | Some True | Some False => byComputing
    | Some False => byComputing

--| A row passes `left.or right` exactly when it passes either.
theorem Sql.Condition.orHolds ∀ (left right: Sql.Condition row) (r: row):
    (left.or right).holds r = (left.holds r || right.holds r) :=
  match knownLeft: left.truth r with
    | None =>
      match knownRight: right.truth r with
        | None | Some True | Some False => byComputing
    | Some True => byComputing
    | Some False =>
      match knownRight: right.truth r with
        | None | Some True | Some False => byComputing

--| Every row of a filtered query, on any database, was a row of the query
--| before and makes the condition true.
theorem Sql.Query.whereSound ∀ (query: Sql.Query db row) (condition: Sql.Condition row) (state: db) (r: row)
    (found: r ∈ (query.where condition).rows state):
    (r ∈ query.rows state) ∧ (condition.holds r = True) :=
  List.memFilter (query.rows state) condition.holds found

--| Adding a condition only narrows: the filtered query has no more rows.
theorem Sql.Query.whereNarrows ∀ (query: Sql.Query db row) (condition: Sql.Condition row) (state: db):
    ((query.where condition).rows state).length ≤ (query.rows state).length :=
  List.lengthFilterLe (query.rows state) condition.holds

--| A filtered query means the plain filter an author would write, for
--| any test that agrees with the condition on every row.
theorem Sql.Query.whereMeans ∀ (query: Sql.Query db row) (condition: Sql.Condition row) (plain: row → Bool)
    (same: ∀ (r: row) => condition.holds r = plain r) (state: db):
    (query.where condition).rows state = (query.rows state).filter plain :=
  List.filterCong (query.rows state) condition.holds plain same

--| A table's query means the table's rows.
theorem Sql.Table.allMeans ∀ (table: Sql.Table db row) (state: db): table.all.rows state = table.rows state :=
  byComputing

--| What `run` gives is an answer a database may give.
theorem Sql.Query.runAllowed ∀ (query: Sql.Query db row) (state: db): query.Allows state (query.run state) :=
  List.permRefl (query.rows state)

--| Every row of any answer a database may give is one of the query's
--| rows on the model.
theorem Sql.Query.allowedFrom ∀ [auto eq: DecEq row] (query: Sql.Query db row) (state: db) (answer: List row)
    (allowed: query.Allows state answer) (r: row)
    (given: r ∈ answer):
    r ∈ query.rows state :=
  List.memPerm answer (query.rows state) allowed r given

--| Every answer a database may give has as many rows as the model's.
theorem Sql.Query.allowedLength ∀ (query: Sql.Query db row) (state: db)
    (answer: List row) (allowed: query.Allows state answer):
    answer.length = (query.rows state).length :=
  List.permLength answer (query.rows state) allowed

--| The model's whole answer is one a database may give.
theorem Sql.Ordered.wholeAllowed ∀ (ordered: Sql.Ordered db row) (state: db):
    ordered.AllowsWhole state (ordered.whole state) :=
  Both
    (List.sortOnPerm (ordered.query.rows state) ordered.rank)
    (List.sortBySorted
      (first second => Ord.compare (ordered.rank first) (ordered.rank second))
      (first second => Ord.leTotal (ordered.rank first) (ordered.rank second))
      (ordered.query.rows state))

--| What `run` gives is an answer a database may give.
theorem Sql.Ordered.runAllowed ∀ (ordered: Sql.Ordered db row) (state: db): ordered.Allows state (ordered.run state) :=
  match limit: ordered.count with
    | None => ordered.wholeAllowed state
    | Some count => Witness (ordered.whole state) (Both (ordered.wholeAllowed state) byComputing)

--| Every row of any answer a database may give to an ordered query, with
--| or without a limit, is one of its query's rows on the model. With
--| [`Sql.Query.whereSound`] that says what every row shown satisfies.
theorem Sql.Ordered.allowedFrom ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row) (state: db) (answer: List row)
    (allowed: ordered.Allows state answer) (r: row)
    (given: r ∈ answer):
    r ∈ ordered.query.rows state :=
  match limit: ordered.count, allowed with
    | None, whole => List.memPerm answer (ordered.query.rows state) whole.left r given
    | Some count, Witness whole (Both isWhole cut) =>
      List.memPerm whole
        (ordered.query.rows state)
        isWhole.left
        r
        (List.memTake whole r count (rewrite <- cut then given))

--| An answer without a limit is in order: each row may come before the
--| next.
theorem Sql.Ordered.allowedSorted ∀ (ordered: Sql.Ordered db row) (state: db) (answer: List row)
    (unlimited: ordered.count = None) (allowed: ordered.Allows state answer):
    List.Sorted ordered.inOrder answer :=
  match limit: ordered.count, allowed with | None, whole => whole.right

--| A write that was refused leaves the model as it was.
theorem Sql.Write.refusedLeaves ∀ (write: Sql.Write db) (state: db) (clash: Sql.Clash)
    (refused: write.apply state = Err clash):
    write.leaves state = state :=
  rewrite refused

--| A write that was saved leaves the state it answered.
theorem Sql.Write.savedLeaves ∀ (write: Sql.Write db) (state after: db)
    (saved: write.apply state = Ok after):
    write.leaves state = after :=
  rewrite saved

--| Two writes together are saved only if each was: the first on the
--| state before, the second on what the first left.
theorem Sql.Write.thenSaved ∀ (first second: Sql.Write db) (state after: db)
    (saved: (first.then second).apply state = Ok after):
    ∃ (middle: db) => first.apply state = Ok middle ∧ second.apply middle = Ok after :=
  match firstDid: first.apply state with | Ok middle => Witness middle (Both byComputing saved)

--| Two writes together are refused only for a cause one of them had: the
--| first on the state before, or the second on what the first would have
--| left. Either way nothing is saved ([`Sql.Write.refusedLeaves`]).
theorem Sql.Write.thenRefused ∀ (first second: Sql.Write db) (state: db) (clash: Sql.Clash)
    (refused: (first.then second).apply state = Err clash):
    first.apply state = Err clash
      ∨ (∃ (middle: db) => first.apply state = Ok middle ∧ second.apply middle = Err clash) :=
  match firstDid: first.apply state with
    | Ok middle => Inr (Witness middle (Both byComputing refused))
    | Err other => Inl refused

--| A table's rows that were settled are the rows the model now has, and
--| no two share a key or unique constraint.
theorem Sql.Table.settleSaved ∀ (table: Sql.Table db row) (state after: db) (new: List row)
    (saved: table.settle state new = Ok after):
    after = table.put state new ∧ table.sound after = True :=
  match taken: table.uniques.find (unique => !(unique.kept new)) with
    | None =>
      match missing: table.references.find (reference => !(new.all (reference.present (table.put state new)))) with
        | None =>
          match used: table.referredBy.find (referrer => !(referrer.intact (table.put state new))) with
            | None =>
              let same: table.put state new = after := Result.okInjective saved
              let kept: table.uniques.all (.kept new) = True :=
                Eq.trans
                  (List.allCong table.uniques (.kept new) (unique => !(!(unique.kept new))) (unique => cases))
                  (List.findNoneAll table.uniques (unique => !(unique.kept new)) taken)
              Both same.flipped (rewrite <- same, table.stored state new then kept)

--| An insert that was saved adds that row to its table and changes
--| nothing else, and the table's keys are still distinct.
theorem Sql.Table.insertSaved ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.insert new).apply state = Ok after):
    after = table.put state [new, ..table.rows state] ∧ table.sound after = True :=
  table.settleSaved state after [new, ..table.rows state] saved

--| A `set` that was saved changes the rows its condition is true of,
--| leaves the others and every other table, and the table's keys are
--| still distinct.
theorem Sql.Table.setSaved ∀ (table: Sql.Table db row) (state after: db)
    (changes: List (Sql.Change row)) (condition: Sql.Condition row)
    (saved: (table.set changes condition).apply state = Ok after):
    after = table.put state ((table.rows state).map (r => if condition.holds r then Sql.Change.all changes r else r))
      ∧ table.sound after = True :=
  table.settleSaved state after _ saved

--| A `change` that was saved replaces the row with that key, leaves the
--| others and every other table, and the table's keys are still distinct.
theorem Sql.Table.changeSaved ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.change new).apply state = Ok after):
    after = table.put state ((table.rows state).map (r => if table.key.clash r new then new else r))
      ∧ table.sound after = True :=
  table.settleSaved state after _ saved

--| A `delete` that was saved removes the rows its condition is true of,
--| leaves the others and every other table, and the table's keys are
--| still distinct.
theorem Sql.Table.deleteSaved ∀ (table: Sql.Table db row) (state after: db) (condition: Sql.Condition row)
    (saved: (table.delete condition).apply state = Ok after):
    after = table.put state ((table.rows state).filter (r => !(condition.holds r))) ∧ table.sound after = True :=
  table.settleSaved state after _ saved

--| `Taken` is said only when it is so: the rows as the write would leave
--| them have two that share the named key or unique constraint. Every
--| write on one table is a `settle` of its new rows, so this reads any
--| of them.
theorem Sql.Table.settleTaken ∀ (table: Sql.Table db row) (state: db) (new: List row) (name: Text) (columns: List Text)
    (refused: table.settle state new = Err (Taken name columns)):
    ∃ (unique ∈ table.uniques) => unique.columns = columns ∧ unique.kept new = False :=
  match taken: table.uniques.find (unique => !(unique.kept new)) with
    | Some unique =>
      let found := List.findSome table.uniques (unique => !(unique.kept new)) unique taken
      let sameColumns: unique.columns = columns := cases
      (unique, found.right, Both sameColumns (Bool.notTrue (unique.kept new) found.left))
    | None =>
      match missing: table.references.find (reference => !(new.all (reference.present (table.put state new)))) with
        | None =>
          match used: table.referredBy.find (referrer => !(referrer.intact (table.put state new))) with
            | None => cases

--| `Missing` is said only when it is so: in the state the write would
--| leave, some row of the table points, through the named column, at no
--| row of the target.
theorem Sql.Table.settleMissing ∀ (table: Sql.Table db row) (state: db) (new: List row) (name column target: Text)
    (refused: table.settle state new = Err (Missing name column target)):
    ∃ (reference ∈ table.references) => reference.column = column
      ∧ reference.target = target
      ∧ new.all (reference.present (table.put state new)) = False :=
  match taken: table.uniques.find (unique => !(unique.kept new)) with
    | None =>
      match missing: table.references.find (reference => !(new.all (reference.present (table.put state new)))) with
        | Some reference =>
          let found :=
            List.findSome table.references
              (reference => !(new.all (reference.present (table.put state new))))
              reference
              missing
          let sameColumn: reference.column = column := cases
          let sameTarget: reference.target = target := cases
          (
            reference,
            found.right,
            Both sameColumn
              (Both sameTarget (Bool.notTrue (new.all (reference.present (table.put state new))) found.left))
          )
        | None =>
          match used: table.referredBy.find (referrer => !(referrer.intact (table.put state new))) with
            | None => cases

--| `StillUsed` is said only when it is so: in the state the write would
--| leave, some row of the table named `by` points, through the named
--| column, at no row of this one.
theorem Sql.Table.settleUsed ∀ (table: Sql.Table db row) (state: db) (new: List row) (name by column: Text)
    (refused: table.settle state new = Err (StillUsed name by column)):
    ∃ (referrer ∈ table.referredBy) => referrer.table = by
      ∧ referrer.column = column
      ∧ referrer.intact (table.put state new) = False :=
  match taken: table.uniques.find (unique => !(unique.kept new)) with
    | None =>
      match missing: table.references.find (reference => !(new.all (reference.present (table.put state new)))) with
        | None =>
          match used: table.referredBy.find (referrer => !(referrer.intact (table.put state new))) with
            | Some referrer =>
              let found :=
                List.findSome table.referredBy (referrer => !(referrer.intact (table.put state new))) referrer used
              let sameTable: referrer.table = by := cases
              let sameColumn: referrer.column = column := cases
              (
                referrer,
                found.right,
                Both sameTable (Both sameColumn (Bool.notTrue (referrer.intact (table.put state new)) found.left))
              )

--| An insert into a table whose keys were distinct is refused as `Taken`
--| only for its stated cause: a row already there shares the new row's
--| value of the named key or unique constraint.
theorem Sql.Table.insertTaken ∀ (table: Sql.Table db row) (state: db) (new: row) (name: Text) (columns: List Text)
    (sound: table.sound state = True)
    (refused: (table.insert new).apply state = Err (Taken name columns)):
    ∃ (unique ∈ table.uniques) => unique.columns = columns ∧ (table.rows state).any (unique.clash new) = True :=
  match table.settleTaken state [new, ..table.rows state] name columns refused with
    | (unique, member, Both sameColumns broken) =>
      let wasKept: unique.kept (table.rows state) = True :=
        List.allMember (.kept (table.rows state)) table.uniques sound unique member
      let clashes: (table.rows state).any (unique.clash new) = True := cases
      (unique, member, Both sameColumns clashes)

--| What `kept` says, pair by pair: of any two of the rows, the earlier
--| and the later don't share the key.
theorem Sql.Unique.keptApart ∀ (unique: Sql.Unique row) (rows: List row)
    (kept: unique.kept rows = True) (first second: row)
    (together: (first, second) ∈ rows.pairs):
    unique.clash first second = False :=
  match rows with
    | [head, ..rest] =>
      match noClash: rest.any (unique.clash head), keptRest: unique.kept rest with
        | False, True =>
          match (List.memPairsCons first second head rest).forward together with
            | Inl (Both isHead later) =>
              rewrite isHead then (List.anyReadsFalse rest (unique.clash head)).forward noClash second later
            | Inr inRest => unique.keptApart rest keptRest first second inRest

--| Two rows with the same values in a key's columns, none of them null,
--| share the key.
theorem Sql.Unique.clashOfSame ∀ (unique: Sql.Unique row) (a b: row)
    (present: (unique.values a).any .isNull = False)
    (same: unique.values a = unique.values b):
    unique.clash a b = True :=
  rewrite present, <- same then DecEq.refl (unique.values a)
