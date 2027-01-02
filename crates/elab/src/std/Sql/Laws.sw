import Sql.Clash (Taken, Missing, StillUsed)

-- What an author may lean on, by name. Each is about the model; that a
-- database agrees with the model is tested, not proved
-- (docs/proposals/sql-library.md).

--| A row that passes `(Sql.is x).on field` holds `x` in that column.
theorem Sql.isSound ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] (of: FieldOf row a) (x: a) (r: row)
    (passes: ((Sql.is x).on of).holds r = True):
    of.get r = x :=
  match isNull: (stored.write (of.get r)).isNull || (stored.write x).isNull with
    | False =>
      match same: of.get r == x with
        | True => DecEq.sound same

--| A row with `x` in the column passes `(Sql.is x).on field`: the other half
--| of [`Sql.isSound`], for a value that isn't null.
theorem Sql.isFinds ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] [x: a] (of: FieldOf row a) (r: row)
    (same: of.get r = x)
    [auto present: (stored.write x).isNull = False]:
    ((Sql.is x).on of).holds r = True :=
  rewrite same, present, DecEq.refl x

--| A row passes the opposite of a condition only if it fails the
--| condition. The reverse is false: a row for which the condition is
--| unknown passes neither.
theorem Sql.Condition.notSound ∀ (condition: Sql.Condition row) (r: row)
    (passes: condition.not.holds r = True):
    condition.holds r = False :=
  match known: condition.truth r with | Some False => byComputing

--| A row passes `Sql.isNull.on field` exactly when the column is `None` there.
theorem Sql.isNullHolds ∀ (of: FieldOf row (Option a)) (r: row): (Sql.isNull.on of).holds r = (of.get r).isNone :=
  match value: of.get r with | None | Some _ => byComputing

--| A row that passes `Sql.isNull.on field` has `None` in the column.
theorem Sql.isNullSound ∀ (of: FieldOf row (Option a)) (r: row)
    (passes: (Sql.isNull.on of).holds r = True):
    of.get r = None :=
  match value: of.get r with | None => byComputing

--| A row with `None` in the column passes `Sql.isNull.on field`.
theorem Sql.isNullFinds ∀ (of: FieldOf row (Option a)) (r: row)
    (none: of.get r = None):
    (Sql.isNull.on of).holds r = True :=
  rewrite Sql.isNullHolds of r, none

--| A row passes `Sql.notNull.on field` exactly when the column has a value
--| there.
theorem Sql.notNullHolds ∀ (of: FieldOf row (Option a)) (r: row): (Sql.notNull.on of).holds r = (of.get r).isSome :=
  match value: of.get r with | None | Some _ => byComputing

--| A row passes `(Sql.is x).on field` exactly when the column is `x` there, for
--| a column of any type that is never written as null. For a type of your own,
--| such as a `type JobId = new Nat`, `never` is `_ => byComputing`:
--|
--|     rewrite Sql.isHolds .job job task (_ => byComputing) then …
--|
--| For the library's types there are laws that don't ask, such as
--| [`Sql.isHoldsNat`]. Where a value may be null only one half is true,
--| [`Sql.isSound`]: a null isn't equal to itself.
theorem Sql.isHolds ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] (of: FieldOf row a) (x: a) (r: row)
    (never: ∀ (y: a) => (stored.write y).isNull = False):
    ((Sql.is x).on of).holds r = (of.get r == x) :=
  match same: of.get r == x with | True | False => rewrite never x, never (of.get r)

--| A row passes `(Sql.is x).on field`, for a column of numbers, exactly when the
--| column is `x` there. For a column of another type, [`Sql.isHolds`].
theorem Sql.isHoldsNat ∀ (of: FieldOf row Nat) (x: Nat) (r: row): ((Sql.is x).on of).holds r = (of.get r == x) := cases

--| A row passes `(Sql.atLeast x).on field`, for a column of numbers, exactly
--| when the column is `x` or more there.
theorem Sql.atLeastHoldsNat ∀ (of: FieldOf row Nat) (x: Nat) (r: row):
    ((Sql.atLeast x).on of).holds r = (x ≤ of.get r) :=
  cases

--| A row passes `((Sql.atLeast x).on field).not`, for a column of numbers,
--| exactly when the column is less than `x` there.
theorem Sql.notAtLeastHoldsNat ∀ (of: FieldOf row Nat) (x: Nat) (r: row):
    ((Sql.atLeast x).on of).not.holds r = (of.get r < x) :=
  cases

--| A row passes `(Sql.atMost x).on field`, for a column of numbers, exactly when
--| the column is `x` or less there.
theorem Sql.atMostHoldsNat ∀ (of: FieldOf row Nat) (x: Nat) (r: row): ((Sql.atMost x).on of).holds r = (of.get r ≤ x) :=
  cases

--| A row passes `((Sql.atMost x).on field).not`, for a column of numbers,
--| exactly when the column is more than `x` there.
theorem Sql.notAtMostHoldsNat ∀ (of: FieldOf row Nat) (x: Nat) (r: row):
    ((Sql.atMost x).on of).not.holds r = (x < of.get r) :=
  cases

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
    (found: r ∈ (query.whereThat condition).rows state):
    (r ∈ query.rows state) ∧ (condition.holds r = True) :=
  List.memFilterElim (query.rows state) condition.holds found

--| Adding a condition only narrows: the filtered query has no more rows.
theorem Sql.Query.whereNarrows ∀ (query: Sql.Query db row) (condition: Sql.Condition row) (state: db):
    ((query.whereThat condition).rows state).length ≤ (query.rows state).length :=
  List.lengthFilterLe (query.rows state) condition.holds

--| A filtered query means the plain filter an author would write, for
--| any test that agrees with the condition on every row.
theorem Sql.Query.whereMeans ∀ (query: Sql.Query db row) (condition: Sql.Condition row) (plain: row → Bool)
    (same: ∀ (r: row) => condition.holds r = plain r) (state: db):
    (query.whereThat condition).rows state = (query.rows state).filter plain :=
  List.filterCong (query.rows state) condition.holds plain same

--| The rows that pass every one of the tests, taken one test after another.
def Sql.passing (rows: List row) (tests: List (row → Bool)): List row :=
  tests.foldLeft rows (left asked => left.filter asked)

--| That a row passes every one of the tests: for the tests of a query, a
--| proof for each of its conditions, in order, as `(first, second, ())`.
def Sql.PassesAll: (tests: List (row → Bool)) → (r: row) → Prop
  | [], _ => Unit
  | [asked, ..rest], r => asked r = True ∧ Sql.PassesAll rest r

--| A row that passes every test is among those that do.
theorem Sql.passingFinds ∀ (rows: List row) (tests: List (row → Bool)) (r: row)
    (member: r ∈ rows)
    (passes: Sql.PassesAll tests r):
    r ∈ Sql.passing rows tests :=
  match tests with
    | [] => member
    | [asked, ..rest] =>
      Sql.passingFinds (rows.filter asked) rest r (List.memFilterIntro rows asked member passes.left) passes.right

--| That the rows a query found are those of `rows` that pass its tests. It is
--| found by computing for a query made from a table with `.where` and the
--| others like it.
type Sql.Narrows (row: Type) (found: List row) (passing: List row): Prop = {
  same: found = passing
}

--| Finds a [`Sql.Narrows`] by comparing the two.
instance Sql.decNarrows (rows: List row): Decidable (Sql.Narrows row rows rows) :=
  { holds = True, sound = yes => { same = byComputing }, complete = given => byComputing }

--| A query that found nothing: no row of the table passes all its tests.
theorem Sql.Query.noneFound ∀ [rows: List row] [state: db] [r: row] (query: Sql.Query db row)
    (none: query.rows state = [])
    (member: r ∈ rows)
    [auto narrows: Sql.Narrows row (query.rows state) (Sql.passing rows (query.tests state))]
    (passes: Sql.PassesAll (query.tests state) r):
    Void :=
  let found := Sql.passingFinds rows (query.tests state) r member passes
  rewrite <- narrows.same, none at found then found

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
  List.memPermElim answer (query.rows state) allowed r given

--| Every answer a database may give holds every row of the query.
theorem Sql.Query.allowedAll ∀ [auto eq: DecEq row] (query: Sql.Query db row) (state: db) (answer: List row)
    (allowed: query.Allows state answer) (r: row)
    (found: r ∈ query.rows state):
    r ∈ answer :=
  List.memPermElim (query.rows state) answer (List.permSym answer (query.rows state) allowed) r found

--| Every answer a database may give has as many rows as the model's.
theorem Sql.Query.allowedLength ∀ (query: Sql.Query db row) (state: db)
    (answer: List row) (allowed: query.Allows state answer):
    answer.length = (query.rows state).length :=
  List.permLength answer (query.rows state) allowed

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
  match firstFits: first.refused with
    | None =>
      match secondFits: second.refused with
        | None =>
          match firstDid: first.apply state with
            | Ok middle => Witness middle (Both byComputing saved)

--| Two writes together are saved when each is: the first on the state
--| before, the second on what the first leaves, neither refused before
--| sending. The other way round from [`Sql.Write.thenSaved`].
theorem Sql.Write.thenSaves ∀ [state middle after: db] (first second: Sql.Write db)
    (firstFits: first.refused = None)
    (secondFits: second.refused = None)
    (firstSaved: first.apply state = Ok middle)
    (secondSaved: second.apply middle = Ok after):
    (first.then second).apply state = Ok after :=
  rewrite firstFits, secondFits, firstSaved then secondSaved

--| Two writes together are refused only for a cause one of them had: a
--| value known before sending that a database can't hold (`refused`), or
--| the first on the state before, or the second on what the first would
--| have left. Either way nothing is saved
--| ([`Sql.Write.refusedLeaves`]).
theorem Sql.Write.thenRefused ∀ (first second: Sql.Write db) (state: db) (clash: Sql.Clash)
    (refused: (first.then second).apply state = Err clash):
    (first.then second).refused = Some clash
      ∨ first.apply state = Err clash
      ∨ (∃ (middle: db) => first.apply state = Ok middle ∧ second.apply middle = Err clash) :=
  let cause := (result: Result db Sql.Clash) =>
    match result with
      | Err why => Some why
      | Ok _ => None
  match firstFits: first.refused with
    | Some known => Inl (Eq.cong cause refused)
    | None =>
      match secondFits: second.refused with
        | Some known => Inl (Eq.cong cause refused)
        | None =>
          match firstDid: first.apply state with
            | Ok middle => Inr (Inr (Witness middle (Both byComputing refused)))
            | Err other => Inr (Inl refused)

--| A write whose refusal before sending is also its model's answer, on
--| every state: what `refused` should mean, and does for every write the
--| library makes ([`Sql.Table.insertHonest`], `setHonest`,
--| `changeHonest`, `deleteHonest`, [`Sql.Write.thenHonest`]). A write
--| made by hand without `refused` is honest too
--| ([`Sql.Write.plainHonest`]).
def Sql.Write.Honest (write: Sql.Write db): Prop :=
  ∀ (state: db) (clash: Sql.Clash) (known: write.refused = Some clash) => write.apply state = Err clash

--| An honest write either refuses nothing before sending, or leaves every state
--| as it was: the two cases of a proof about a loop that passes over what is
--| refused.
theorem Sql.Write.refusedOrNot ∀ (write: Sql.Write db) (honest: write.Honest):
    write.refused = None ∨ (write.refused.isNone = False ∧ ∀ (state: db) => write.leaves state = state) :=
  match known: write.refused with
    | None => Inl byComputing
    | Some clash => Inr (byComputing, (state => write.refusedLeaves state clash (honest state clash known)))

--| A write that refuses nothing before sending is honest.
theorem Sql.Write.plainHonest ∀ (write: Sql.Write db) (plain: write.refused = None): write.Honest :=
  state clash known => Void.impossible (Option.someNotNone clash (Eq.trans known.flipped plain))

--| An insert refused before sending is refused by the model, whatever
--| the state.
theorem Sql.Table.insertHonest ∀ (table: Sql.Table db row) (new: row): (table.insert new).Honest := state clash known =>
  match fit: table.insertRefusal new with | Some other => Eq.cong Err (Option.someInjective known)

--| A `set` refused before sending is refused by the model, whatever the
--| state.
theorem Sql.Table.setHonest ∀ (table: Sql.Table db row) (changes: List (Sql.Change row)) (condition: Sql.Condition row):
    (table.setThat changes condition).Honest :=
  state clash known => match fit: table.setRefusal changes with | Some other => Eq.cong Err (Option.someInjective known)

--| A `change` refused before sending is refused by the model, whatever
--| the state.
theorem Sql.Table.changeHonest ∀ (table: Sql.Table db row) (new: row): (table.change new).Honest := state clash known =>
  match fit: table.changeRefusal new with | Some other => Eq.cong Err (Option.someInjective known)

--| A delete is never refused before sending.
theorem Sql.Table.deleteHonest ∀ (table: Sql.Table db row) (condition: Sql.Condition row):
    (table.deleteThat condition).Honest :=
  (table.deleteThat condition).plainHonest byComputing

--| Two writes together are honest, whatever they are: the model of
--| `then` answers the refusal before sending first.
theorem Sql.Write.thenHonest ∀ (first second: Sql.Write db): (first.then second).Honest := state clash known =>
  match firstFits: first.refused with
    | Some other => Eq.cong Err (Option.someInjective known)
    | None =>
      match secondFits: second.refused with
        | Some other => Eq.cong Err (Option.someInjective known)

--| [`Sql.Write.thenRefused`] for honest writes, with no word of
--| `refused`: two writes together are refused only for a cause one of
--| them had, which is the first's on the state before, or the second's
--| on what the first would have left, or the second's on every state
--| (a value no database can hold, known before anything is sent; then
--| the first may have had a cause of its own, which goes unsaid, so the
--| third case can't be folded into the other two: an insert of a taken
--| key, then one of a value that can't be held, answers `CantHold`).
--|
--| By cases on each write's `refused`: a clash there is the clash
--| answered, and honesty turns it into a fact about `apply`; with
--| neither, it is [`Sql.Write.thenRefused`]'s argument.
theorem Sql.Write.thenRefusedHonest ∀ (first second: Sql.Write db) (firstHonest: first.Honest)
    (secondHonest: second.Honest) (state: db) (clash: Sql.Clash)
    (refused: (first.then second).apply state = Err clash):
    first.apply state = Err clash
      ∨ (∃ (middle: db) => first.apply state = Ok middle ∧ second.apply middle = Err clash)
      ∨ (∀ (any: db) => second.apply any = Err clash) :=
  let cause := (result: Result db Sql.Clash) =>
    match result with
      | Err why => Some why
      | Ok _ => None
  match firstFits: first.refused with
    | Some known =>
      let same: known = clash := Option.someInjective (Eq.cong cause refused)
      Inl (firstHonest state clash (Eq.trans firstFits (Eq.cong Some same)))
    | None =>
      match secondFits: second.refused with
        | Some known =>
          let same: known = clash := Option.someInjective (Eq.cong cause refused)
          Inr (Inr (any => secondHonest any clash (Eq.trans secondFits (Eq.cong Some same))))
        | None =>
          match firstDid: first.apply state with
            | Ok middle => Inr (Inl (Witness middle (Both byComputing refused)))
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
                  (List.allCong table.uniques (.kept new) (unique => !(!(unique.kept new))) (unique =>
                    (Bool.notNot (unique.kept new)).flipped))
                  (List.findNoneAll table.uniques (unique => !(unique.kept new)) taken)
              Both same.flipped (rewrite <- same, table.stored state new then kept)

--| An insert that was saved adds that row to its table and changes
--| nothing else, and the table's keys are still distinct.
theorem Sql.Table.insertSaved ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.insert new).apply state = Ok after):
    after = table.put state [new, ..table.rows state] ∧ table.sound after = True :=
  match fit: table.insertRefusal new with | None => table.settleSaved state after [new, ..table.rows state] saved

--| A `set` that was saved changes the rows its condition is true of,
--| leaves the others and every other table, and the table's keys are
--| still distinct.
theorem Sql.Table.setSaved ∀ (table: Sql.Table db row) (state after: db)
    (changes: List (Sql.Change row)) (condition: Sql.Condition row)
    (saved: (table.setThat changes condition).apply state = Ok after):
    after = table.put state ((table.rows state).map (r => if condition.holds r then Sql.Change.all changes r else r))
      ∧ table.sound after = True :=
  match fit: table.setRefusal changes with
    | None =>
      match kept: table.setBreaks changes condition (table.rows state) with
        | None => table.settleSaved state after _ saved

--| A `change` that was saved replaces the row with that key, leaves the
--| others and every other table, and the table's keys are still distinct.
theorem Sql.Table.changeSaved ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.change new).apply state = Ok after):
    after = table.put state ((table.rows state).map (r => if table.key.clash r new then new else r))
      ∧ table.sound after = True :=
  match fit: table.changeRefusal new with | None => table.settleSaved state after _ saved

--| A `delete` that was saved removes the rows its condition is true of,
--| leaves the others and every other table, and the table's keys are
--| still distinct.
theorem Sql.Table.deleteSaved ∀ (table: Sql.Table db row) (state after: db) (condition: Sql.Condition row)
    (saved: (table.deleteThat condition).apply state = Ok after):
    after = table.put state ((table.rows state).filter (r => !(condition.holds r))) ∧ table.sound after = True :=
  table.settleSaved state after _ saved

--| `Taken` is said only when it is so: the rows as the write would leave
--| them have two that share the key or a unique constraint. Every
--| write on one table is a `settle` of its new rows, so this reads any
--| of them.
theorem Sql.Table.settleTaken ∀ (table: Sql.Table db row) (state: db) (new: List row) (name: Text)
    (refused: table.settle state new = Err (Taken name)):
    ∃ (unique ∈ table.uniques) => unique.kept new = False :=
  match taken: table.uniques.find (unique => !(unique.kept new)) with
    | Some unique =>
      let found := List.findSome table.uniques (unique => !(unique.kept new)) unique taken
      (unique, found.right, Bool.notTrue (unique.kept new) found.left)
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

--| An insert refused as `Taken` was refused by the table's constraints
--| on the rows with the new one, not before sending.
theorem Sql.Table.insertSettled ∀ (table: Sql.Table db row) (state: db) (new: row) (name: Text)
    (refused: (table.insert new).apply state = Err (Taken name)):
    table.settle state [new, ..table.rows state] = Err (Taken name) :=
  match made: table.made with
    | None =>
      match kept: table.checks.find (check => !(check.holds new)) with
        | None =>
          match fit: table.unheld new with
            | None => refused

--| A change refused as `Taken` was refused by the table's constraints on
--| the rows as changed, not before sending.
theorem Sql.Table.changeSettled ∀ (table: Sql.Table db row) (state: db) (new: row) (name: Text)
    (refused: (table.change new).apply state = Err (Taken name)):
    table.settle state ((table.rows state).map (r => if table.key.clash r new then new else r)) = Err (Taken name) :=
  match made: table.made with
    | None =>
      (match kept: table.checks.find (check => !(check.holds new)) with
        | None =>
          match fit: table.unheld new with
            | None => refused)
    | Some column =>
      match inKey: table.key.columns.contains column.name with
        | True =>
          match kept: table.checks.find (check => !(check.holds new)) with
            | None =>
              match fit: table.unheld new with
                | None => refused

--| An insert into a table whose keys were distinct is refused as `Taken`
--| only for its stated cause: a row already there shares the new row's
--| value of the key or of a unique constraint. Which rows they are is
--| [`Sql.Table.clashing`]'s to find.
theorem Sql.Table.insertTaken ∀ (table: Sql.Table db row) (state: db) (new: row) (name: Text)
    (sound: table.sound state = True)
    (refused: (table.insert new).apply state = Err (Taken name)):
    ∃ (unique ∈ table.uniques) => (table.rows state).any (unique.clash new) = True :=
  match table.insertSettled state new name refused with
    | settled =>
      match table.settleTaken state [new, ..table.rows state] name settled with
        | (unique, member, broken) =>
          let wasKept: unique.kept (table.rows state) = True :=
            List.allMember (.kept (table.rows state)) table.uniques sound unique member
          let clashes: (table.rows state).any (unique.clash new) = True := cases
          (unique, member, clashes)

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

--| Fields in which two rows hold the same values, none null, are all the
--| same by SQL's `=`.
theorem Sql.Field.allSameOfEqual ∀ (fields: List (Sql.Field row)) (new r: row)
    (present: (fields.map (.write new)).any .isNull = False)
    (same: fields.map (.write new) = fields.map (.write r)):
    Sql.Field.allSame fields new r = Some True :=
  match fields with
    | [] => byComputing
    | [field, ..rest] =>
      match headNull: (field.write new).isNull, restNull: (rest.map (.write new)).any .isNull with
        | False, False =>
          let heads: field.write new = field.write r := cases
          let tails: rest.map (.write new) = rest.map (.write r) := cases
          rewrite <- heads, headNull, DecEq.refl (field.write new), Sql.Field.allSameOfEqual rest new r restNull tails

--| A row that clashes with `new` on a key passes the key's `shares`
--| condition: the read finds what the model calls a clash.
theorem Sql.Unique.sharesOfClash ∀ (unique: Sql.Unique row) (new r: row)
    (clash: unique.clash new r = True):
    (unique.shares new).holds r = True :=
  match present: (unique.values new).any .isNull, same: unique.values new == unique.values r with
    | False, True => rewrite Sql.Field.allSameOfEqual unique.fields new r present (DecEq.sound same)

--| A row that passes one key's `shares` passes the "or" of them all.
theorem Sql.Unique.anySharesOfMember ∀ (uniques: List (Sql.Unique row)) (unique: Sql.Unique row) (new r: row)
    (member: unique ∈ uniques)
    (passes: (unique.shares new).holds r = True):
    (Sql.Unique.anyShares uniques new).holds r = True :=
  match uniques, member with
    | [only], Inl same => rewrite same then passes
    | [first, second, ..rest], Inl same =>
      rewrite Sql.Condition.orHolds (first.shares new) (Sql.Unique.anyShares [second, ..rest] new) r, same, passes
    | [first, second, ..rest], Inr later =>
      rewrite Sql.Condition.orHolds (first.shares new) (Sql.Unique.anyShares [second, ..rest] new) r,
          Sql.Unique.anySharesOfMember [second, ..rest] unique new r later passes then
        cases

--| After a `Taken`, the read finds the cause: in a table whose keys were
--| distinct, [`Sql.Table.clashing`] gives at least one row, and it is a
--| row of the table.
theorem Sql.Table.insertTakenFound ∀ (table: Sql.Table db row) (state: db) (new: row) (name: Text)
    (sound: table.sound state = True)
    (refused: (table.insert new).apply state = Err (Taken name)):
    ∃ (r ∈ (table.clashing new).rows state) => r ∈ table.rows state :=
  match table.insertTaken state new name sound refused with
    | (unique, member, clashes) =>
      match (List.anyReads (table.rows state) (unique.clash new)).forward clashes with
        | Witness r (Both inTable clash) => (
          r,
          List.memFilterIntro
            (table.rows state)
            (Sql.Unique.anyShares table.uniques new).holds
            inTable
            (Sql.Unique.anySharesOfMember table.uniques unique new r member (unique.sharesOfClash new r clash)),
          inTable
        )

--| An insert succeeds when nothing is in its way: in a table whose keys
--| are distinct, a row a database can hold that clashes with none there on any key, with
--| every reference present and intact in the state it would leave, is
--| saved, and that state is the answer.
theorem Sql.Table.insertSucceeds ∀ (table: Sql.Table db row) (state: db) (new: row)
    (sound: table.sound state = True)
    (fits: table.insertRefusal new = None)
    (free: ∀ (unique ∈ table.uniques) => (table.rows state).any (unique.clash new) = False)
    (present: ∀ (reference ∈ table.references) => [new, ..table.rows state].all
      (reference.present (table.put state [new, ..table.rows state]))
      = True)
    (intact: ∀ (referrer ∈ table.referredBy) => referrer.intact (table.put state [new, ..table.rows state]) = True):
    (table.insert new).apply state = Ok (table.put state [new, ..table.rows state]) :=
  let after := table.put state [new, ..table.rows state]
  let noneTaken :=
    List.findNoneOfMem (unique => !(unique.kept [new, ..table.rows state])) table.uniques (unique member =>
      let wasKept: unique.kept (table.rows state) = True :=
        List.allMember (.kept (table.rows state)) table.uniques sound unique member
      rewrite free unique member, wasKept)
  let noneMissing :=
    List.findNoneOfMem
      (reference => !([new, ..table.rows state].all (reference.present after)))
      table.references
      (reference member => rewrite present reference member)
  let noneUsed := List.findNoneOfMem (referrer => !(referrer.intact after)) table.referredBy (referrer member =>
    rewrite intact referrer member)
  rewrite fits, noneTaken, noneMissing, noneUsed

--| A three-valued "and" is true only when both sides are.
theorem Sql.and3True ∀ (a b: Option Bool) (both: Sql.and3 a b = Some True): a = Some True ∧ b = Some True := cases

--| The other way from [`Sql.Field.allSameOfEqual`]: fields all the same
--| by SQL's `=` hold equal values in the two rows, none of them null.
theorem Sql.Field.equalOfAllSame ∀ (fields: List (Sql.Field row)) (new r: row)
    (same: Sql.Field.allSame fields new r = Some True):
    (fields.map (.write new)).any .isNull = False ∧ fields.map (.write new) = fields.map (.write r) :=
  match fields with
    | [] => Both byComputing byComputing
    | [field, ..rest] =>
      match Sql.and3True (field.same new r) (Sql.Field.allSame rest new r) same with
        | Both head tail =>
          match nullR: (field.write r).isNull, nullNew: (field.write new).isNull, equal: field.write r
            == field.write new with
            | False, False, True =>
              match Sql.Field.equalOfAllSame rest new r tail with
                | Both present values => Both present (rewrite DecEq.sound equal, values)

--| A row that passes a key's `shares` condition clashes with `new` on
--| the key: with [`Sql.Unique.sharesOfClash`], the read and the model
--| agree on what a clash is.
theorem Sql.Unique.clashOfShares ∀ (unique: Sql.Unique row) (new r: row)
    (passes: (unique.shares new).holds r = True):
    unique.clash new r = True :=
  match same: Sql.Field.allSame unique.fields new r with
    | Some True =>
      match Sql.Field.equalOfAllSame unique.fields new r same with
        | Both present values => unique.clashOfSame new r present values

--| A clash is the same either way round.
theorem Sql.Unique.clashFlip ∀ (unique: Sql.Unique row) (a b: row)
    (clash: unique.clash a b = True):
    unique.clash b a = True :=
  match present: (unique.values a).any .isNull, same: unique.values a == unique.values b with
    | False, True => rewrite <- DecEq.sound same, present then DecEq.refl (unique.values a)

--| Two rows that each clash with a third clash with each other.
theorem Sql.Unique.clashVia ∀ (unique: Sql.Unique row) (a b via: row)
    (first: unique.clash a via = True)
    (second: unique.clash b via = True):
    unique.clash a b = True :=
  match presentA: (unique.values a).any .isNull, sameA: unique.values a
    == unique.values via, presentB: (unique.values b).any .isNull, sameB: unique.values b == unique.values via with
    | False, True, False, True =>
      unique.clashOfSame a b presentA (Eq.trans (DecEq.sound sameA) (DecEq.sound sameB).flipped)

--| When rows that kept a key no longer keep it after each is passed
--| through `f`, two of them clash afterwards: an earlier and a later one.
theorem Sql.Unique.brokenBy ∀ (unique: Sql.Unique row) (f: row → row) (rows: List row)
    (kept: unique.kept rows = True)
    (broken: unique.kept (rows.map f) = False):
    ∃ (pair ∈ rows.pairs) => unique.clash (f pair.fst) (f pair.snd) = True :=
  match rows with
    | [head, ..rest] =>
      match noClash: rest.any (unique.clash head), keptRest: unique.kept rest with
        | False, True =>
          match hit: (rest.map f).any (unique.clash (f head)) with
            | True =>
              match (List.anyReads (rest.map f) (unique.clash (f head))).forward hit with
                | Witness after (Both inMapped clash) =>
                  match List.memMapElim f after rest inMapped with
                    | Witness later (Both inRest isAfter) => (
                      (head, later),
                      (List.memPairsCons head later head rest).backward (Inl (Both byComputing inRest)),
                      rewrite isAfter then clash
                    )
            | False =>
              match unique.brokenBy f rest keptRest broken with
                | (pair, member, clash) =>
                  match pair with
                    | (first, second) =>
                      ((first, second), (List.memPairsCons first second head rest).backward (Inr member), clash)

--| A row of the table that clashes with `new` on one of the table's keys,
--| and not on its own key, is one [`Sql.Table.blocking`] finds.
theorem Sql.Table.blockingOfClash ∀ (table: Sql.Table db row) (state: db) (new r: row) (unique: Sql.Unique row)
    (inTable: r ∈ table.rows state)
    (member: unique ∈ table.uniques)
    (apart: table.key.clash r new = False)
    (hit: unique.clash new r = True):
    r ∈ (table.blocking new).rows state :=
  let onKey: (table.key.shares new).holds r = False := match passes: (table.key.shares new).holds r with
    | False => byComputing
    | True =>
      (Bool.falseNotTrue
        (Eq.trans apart.flipped (table.key.clashFlip new r (table.key.clashOfShares new r passes)))).impossible
  let other: (Sql.Unique.anyShares table.unique new).holds r = True := match member with
    | Inl isKey =>
      (Bool.falseNotTrue (Eq.trans apart.flipped (table.key.clashFlip new r (rewrite isKey then hit)))).impossible
    | Inr listed => Sql.Unique.anySharesOfMember table.unique unique new r listed (unique.sharesOfClash new r hit)
  List.memFilterIntro
    (table.rows state)
    ((Sql.Unique.anyShares table.unique new).and (table.key.shares new).notTrue).holds
    inTable
    (rewrite Sql.Condition.andHolds (Sql.Unique.anyShares table.unique new) (table.key.shares new).notTrue r,
        other,
        onKey)

--| A `change` refused as taken has a cause the read before it finds: in
--| a table whose keys were distinct, [`Sql.Table.blocking`] gives at
--| least one row, which is why the read is sent first and its answer
--| trusted, with no error to catch.
--|
--| Proof idea: the changed rows no longer keep some key, so two of them
--| clash after the change ([`Sql.Unique.brokenBy`]); they didn't before,
--| so one of the two is the changed row, and both can't be, since two
--| rows with `new`'s key would have clashed on it. The other is the row
--| in the way.
theorem Sql.Table.changeTakenFound ∀ (table: Sql.Table db row) (state: db) (new: row) (name: Text)
    (sound: table.sound state = True)
    (refused: (table.change new).apply state = Err (Taken name)):
    ∃ (r ∈ (table.blocking new).rows state) => r ∈ table.rows state :=
  match table.changeSettled state new name refused with
    | settled =>
      let swap := (r: row) => if table.key.clash r new then new else r
      match table.settleTaken state ((table.rows state).map swap) name settled with
        | (unique, member, broken) =>
          let wasKept: unique.kept (table.rows state) = True :=
            List.allMember (.kept (table.rows state)) table.uniques sound unique member
          let keyKept: table.key.kept (table.rows state) = True :=
            List.allMember (.kept (table.rows state)) table.uniques sound table.key (Inl byComputing)
          match unique.brokenBy swap (table.rows state) wasKept broken with
            | (pair, together, hit) =>
              match pair with
                | (a, b) =>
                  let members := List.memPairs (a, b) (table.rows state) together
                  let apart := unique.keptApart (table.rows state) wasKept a b together
                  let keyApart := table.key.keptApart (table.rows state) keyKept a b together
                  match onA: table.key.clash a new, onB: table.key.clash b new with
                    | False, False => (Bool.falseNotTrue (Eq.trans apart.flipped hit)).impossible
                    | True, True =>
                      (Bool.falseNotTrue (Eq.trans keyApart.flipped (table.key.clashVia a b new onA onB))).impossible
                    | True, False =>
                      (b, table.blockingOfClash state new b unique members.right member onB hit, members.right)
                    | False, True => (
                      a,
                      table.blockingOfClash state new a unique members.left member onA (unique.clashFlip a new hit),
                      members.left
                    )

-- What a saved write leaves, in the shape a proof about a service wants:
-- the table's rows afterwards, each row's origin, and that everything
-- else in the model is as it was.

--| After a saved insert the table holds the new row and the rows it had.
theorem Sql.Table.insertRows ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.insert new).apply state = Ok after):
    table.rows after = [new, ..table.rows state] :=
  rewrite (table.insertSaved state after new saved).left then table.stored state [new, ..table.rows state]

--| A saved insert leaves the rest of the model as it was: `other` is any
--| part the table's rows aren't in, which `apart` says (`rows =>
--| byComputing` for another table of a record of tables).
theorem Sql.Table.insertKeeps ∀ (table: Sql.Table db row) (state after: db) (new: row) (other: db → part)
    (apart: ∀ (rows: List row) => other (table.put state rows) = other state)
    (saved: (table.insert new).apply state = Ok after):
    other after = other state :=
  rewrite (table.insertSaved state after new saved).left then apart [new, ..table.rows state]

--| Every row after a saved `set` was a row before: one the condition was
--| true of, with the changes made, or one it wasn't, as it was.
theorem Sql.Table.setRow ∀ (table: Sql.Table db row) (state after: db)
    (changes: List (Sql.Change row)) (condition: Sql.Condition row)
    (saved: (table.setThat changes condition).apply state = Ok after) (r: row)
    (given: r ∈ table.rows after):
    ∃ (old ∈ table.rows state) => (condition.holds old = True ∧ r = Sql.Change.all changes old)
      ∨ (condition.holds old = False ∧ r = old) :=
  let change := (old: row) => if condition.holds old then Sql.Change.all changes old else old
  let isAfter := (table.setSaved state after changes condition saved).left
  let inChanged: r ∈ (table.rows state).map change :=
    rewrite <- table.stored state ((table.rows state).map change) then (rewrite <- isAfter then given)
  match List.memMapElim change r (table.rows state) inChanged with
    | Witness old (member, same) =>
      match held: condition.holds old with
        | True => (old, member, Inl (Both byComputing same.flipped))
        | False => (old, member, Inr (Both byComputing same.flipped))

--| A row that was there before a saved `set` is there after it, with the changes
--| made if the condition was true of it. [`Sql.Table.setRow`] is the other way
--| round: where each row after it came from.
theorem Sql.Table.setStays ∀ [state after: db] [changes: List (Sql.Change row)] [of: FieldOf row a] [check: Sql.Test a]
    [r: row] (table: Sql.Table db row)
    (saved: (table.set changes of check).apply state = Ok after)
    (there: r ∈ table.rows state):
    (if (check.on of).holds r then Sql.Change.all changes r else r) ∈ table.rows after :=
  rewrite (table.setSaved state after changes (check.on of) saved).left, table.stored state _ then
    List.memMapIntro _ r there (r => if (check.on of).holds r then Sql.Change.all changes r else r)

--| A rule of the kind "at least one row …" after a saved `set`: a row there was,
--| and there still is one, if the changes undo it for none (`keeps`).
--|
--|     Jobs.table.setSome done before.somethingDone (job there isDone => byComputing)
--|
--| `done` says that the `set` was saved, and which it was.
theorem Sql.Table.setSome ∀ [state after: db] [changes: List (Sql.Change row)] [of: FieldOf row a] [check: Sql.Test a]
    [holds: row → Prop] (table: Sql.Table db row)
    (saved: (table.set changes of check).apply state = Ok after)
    (some: ∃ (r ∈ table.rows state) => holds r)
    (keeps: ∀ (r ∈ table.rows state) => holds r → holds (Sql.Change.all changes r)):
    ∃ (r ∈ table.rows after) => holds r :=
  rewrite (table.setSaved state after changes (check.on of) saved).left, table.stored state _ then
    List.someMapIf (check.on of).holds (Sql.Change.all changes) some keeps

--| A saved `set` leaves the rest of the model as it was: `other` is any
--| part the table's rows aren't in, which `apart` says (`rows =>
--| byComputing` for another table of a record of tables).
theorem Sql.Table.setKeeps ∀ (table: Sql.Table db row) (state after: db) (changes: List (Sql.Change row))
    (condition: Sql.Condition row) (other: db → part)
    (apart: ∀ (rows: List row) => other (table.put state rows) = other state)
    (saved: (table.setThat changes condition).apply state = Ok after):
    other after = other state :=
  rewrite (table.setSaved state after changes condition saved).left then apart _

--| Every row after a saved `change` was a row before: the one with the
--| new row's key, replaced by it, or another, as it was.
theorem Sql.Table.changeRow ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.change new).apply state = Ok after) (r: row)
    (given: r ∈ table.rows after):
    ∃ (old ∈ table.rows state) => (table.key.clash old new = True ∧ r = new)
      ∨ (table.key.clash old new = False ∧ r = old) :=
  let change := (old: row) => if table.key.clash old new then new else old
  let isAfter := (table.changeSaved state after new saved).left
  let inChanged: r ∈ (table.rows state).map change :=
    rewrite <- table.stored state ((table.rows state).map change) then (rewrite <- isAfter then given)
  match List.memMapElim change r (table.rows state) inChanged with
    | Witness old (member, same) =>
      match held: table.key.clash old new with
        | True => (old, member, Inl (Both byComputing same.flipped))
        | False => (old, member, Inr (Both byComputing same.flipped))

--| A row that was there before a saved `change` is there after it, or the new
--| row is in its place, when it had the new row's key.
theorem Sql.Table.changeStays ∀ [state after: db] [r new: row] (table: Sql.Table db row)
    (saved: (table.change new).apply state = Ok after)
    (there: r ∈ table.rows state):
    (if table.key.clash r new then new else r) ∈ table.rows after :=
  rewrite (table.changeSaved state after new saved).left, table.stored state _ then
    List.memMapIntro _ r there (r => if table.key.clash r new then new else r)

--| A saved `change` leaves the rest of the model as it was: `other` is
--| any part the table's rows aren't in, which `apart` says (`rows =>
--| byComputing` for another table of a record of tables).
theorem Sql.Table.changeKeeps ∀ (table: Sql.Table db row) (state after: db) (new: row) (other: db → part)
    (apart: ∀ (rows: List row) => other (table.put state rows) = other state)
    (saved: (table.change new).apply state = Ok after):
    other after = other state :=
  rewrite (table.changeSaved state after new saved).left then apart _

--| The rows after a saved `delete` are exactly the rows before that the
--| condition wasn't true of.
theorem Sql.Table.deleteRow ∀ (table: Sql.Table db row) (state after: db) (condition: Sql.Condition row)
    (saved: (table.deleteThat condition).apply state = Ok after) (r: row):
    r ∈ table.rows after ↔ (r ∈ table.rows state) ∧ (condition.holds r = False) :=
  let keep := (old: row) => !(condition.holds old)
  let isAfter: table.rows after = (table.rows state).filter keep :=
    rewrite (table.deleteSaved state after condition saved).left then
      table.stored state ((table.rows state).filter keep)
  {
    forward = given =>
      match List.memFilterElim (table.rows state) keep (rewrite <- isAfter then given) with
        | Both member kept => Both member (Bool.notTrue (condition.holds r) kept),
    backward = was =>
      rewrite isAfter then
        List.memFilterIntro (table.rows state) keep was.left (Bool.notOfFalse (condition.holds r) was.right)
  }

--| A saved `delete` leaves the rest of the model as it was: `other` is
--| any part the table's rows aren't in, which `apart` says (`rows =>
--| byComputing` for another table of a record of tables).
theorem Sql.Table.deleteKeeps ∀ (table: Sql.Table db row) (state after: db)
    (condition: Sql.Condition row) (other: db → part)
    (apart: ∀ (rows: List row) => other (table.put state rows) = other state)
    (saved: (table.deleteThat condition).apply state = Ok after):
    other after = other state :=
  rewrite (table.deleteSaved state after condition saved).left then apart _

--| Rows that were settled left every reference to the table whole: each
--| row that points at it still finds its row. `referrer` is one the table
--| lists in its `referredBy`, a link's [`Sql.Link.back`].
theorem Sql.Table.settleIntact ∀ (table: Sql.Table db row) (state after: db) (new: List row)
    (saved: table.settle state new = Ok after) (referrer: Sql.Referrer db)
    (listed: referrer ∈ table.referredBy):
    referrer.intact after = True :=
  let whole: referrer.intact (table.put state new) = True :=
    match taken: table.uniques.find (unique => !(unique.kept new)) with
      | None =>
        match missing: table.references.find (reference => !(new.all (reference.present (table.put state new)))) with
          | None =>
            match used: table.referredBy.find (referrer => !(referrer.intact (table.put state new))) with
              | None =>
                Bool.notFalse
                  (referrer.intact (table.put state new))
                  (List.findNoneFails table.referredBy
                    (referrer => !(referrer.intact (table.put state new)))
                    used
                    referrer
                    listed)
  rewrite table.settleIs state after new saved then whole

--| A saved `delete` leaves every reference to the table whole: no row
--| that pointed at a removed row is left. For a link `Shop.jobOf` from
--| charges to jobs, `Jobs.table.deleteIntact shop after ((Sql.is id).on
--| (.id)) saved Shop.jobOf.back (Inl byComputing)` says so of every
--| charge, and [`Sql.Link.intactFinds`] gives one charge's job.
theorem Sql.Table.deleteIntact ∀ (table: Sql.Table db row) (state after: db) (condition: Sql.Condition row)
    (saved: (table.deleteThat condition).apply state = Ok after) (referrer: Sql.Referrer db)
    (listed: referrer ∈ table.referredBy):
    referrer.intact after = True :=
  table.settleIntact state after _ saved referrer listed

--| A saved `set` leaves every reference to the table whole: no key that
--| a row points at was changed away.
theorem Sql.Table.setIntact ∀ (table: Sql.Table db row) (state after: db)
    (changes: List (Sql.Change row)) (condition: Sql.Condition row)
    (saved: (table.setThat changes condition).apply state = Ok after) (referrer: Sql.Referrer db)
    (listed: referrer ∈ table.referredBy):
    referrer.intact after = True :=
  match fit: table.setRefusal changes with
    | None =>
      match kept: table.setBreaks changes condition (table.rows state) with
        | None => table.settleIntact state after _ saved referrer listed

--| A saved `change` leaves every reference to the table whole. The new row
--| has the old one's key, but a link may point at another unique column,
--| and that one may have changed.
theorem Sql.Table.changeIntact ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.change new).apply state = Ok after) (referrer: Sql.Referrer db)
    (listed: referrer ∈ table.referredBy):
    referrer.intact after = True :=
  match fit: table.changeRefusal new with | None => table.settleIntact state after _ saved referrer listed
