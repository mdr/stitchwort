import Sql.Clash (Taken, CantHold, IsMade)
import Sql.Value (Whole)

-- The theorems about [`Sql.Table.insertOrChange`] (Sql/InsertOrChange.sw), and
-- its tests.

--| An `insertOrChange` refused before sending is refused by the model,
--| whatever the state.
theorem Sql.Table.insertOrChangeHonest ∀ (table: Sql.Table db row) (new: row): (table.insertOrChange new).Honest :=
  state clash known => match fit: table.insertRefusal new with | Some other => Eq.cong Err (Option.someInjective known)

--| An `insertOrChange` that was saved puts the row in, takes out the one that
--| had its key, leaves the others and every other table, and the table's keys
--| are still distinct.
theorem Sql.Table.insertOrChangeSaved ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.insertOrChange new).apply state = Ok after):
    after = table.put state (table.putIn (table.rows state) new) ∧ table.sound after = True :=
  match fit: table.insertRefusal new with | None => table.settleSaved state after _ saved

--| The table's rows after a saved `insertOrChange`: the row, and those that
--| didn't have its key.
theorem Sql.Table.insertOrChangeRows ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.insertOrChange new).apply state = Ok after):
    table.rows after = table.putIn (table.rows state) new :=
  rewrite (table.insertOrChangeSaved state after new saved).left then table.stored state _

--| The rows after a saved `insertOrChange` are exactly the new row and the
--| rows before that didn't have its key.
theorem Sql.Table.insertOrChangeRow ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.insertOrChange new).apply state = Ok after) (r: row):
    r ∈ table.rows after ↔ r = new ∨ (r ∈ table.rows state ∧ table.key.clash r new = False) :=
  let isAfter := table.insertOrChangeRows state after new saved
  {
    forward = given =>
      let put: r ∈ table.putIn (table.rows state) new := rewrite isAfter at given then given
      match put with
        | Inl isNew => Inl isNew.flipped
        | Inr old =>
          let (there, other) := List.memFilterElim (table.rows state) (table.isOther new) old
          Inr (there, Bool.notTrue _ other),
    backward = was =>
      rewrite isAfter then
        match was with
          | Inl isNew => Inl isNew.flipped
          | Inr (there, other) =>
            Inr (List.memFilterIntro (table.rows state) (table.isOther new) there (Bool.notOfFalse _ other))
  }

--| A saved `insertOrChange` leaves the rest of the model as it was: `other`
--| is any part the table's rows aren't in, which `apart` says (`rows =>
--| byComputing` for another table of a record of tables).
theorem Sql.Table.insertOrChangeKeeps ∀ (table: Sql.Table db row) (state after: db) (new: row) (other: db → part)
    (apart: ∀ (rows: List row) => other (table.put state rows) = other state)
    (saved: (table.insertOrChange new).apply state = Ok after):
    other after = other state :=
  rewrite (table.insertOrChangeSaved state after new saved).left then apart _

--| A saved `insertOrChange` leaves every reference to the table whole. The
--| new row has the old one's key, but a link may point at another unique
--| column, and that one may have changed.
theorem Sql.Table.insertOrChangeIntact ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.insertOrChange new).apply state = Ok after) (referrer: Sql.Referrer db)
    (listed: referrer ∈ table.referredBy):
    referrer.intact after = True :=
  match fit: table.insertRefusal new with | None => table.settleIntact state after _ saved referrer listed

--| After a saved `insertOrChange` the table is [`Sql.Table.Keyed`].
theorem Sql.Table.insertOrChangeKeyed ∀ [table: Sql.Table db row] [state after: db] [new: row]
    (saved: (table.insertOrChange new).apply state = Ok after):
    table.Keyed after :=
  (table.insertOrChangeSaved state after new saved).right

--| A row an `insertOrChange` saved keeps every rule of the table's.
theorem Sql.Table.insertOrChangeKeepsAll ∀ [table: Sql.Table db row] [state after: db] (new: row)
    (saved: (table.insertOrChange new).apply state = Ok after):
    table.checks.all (.holds new) = True :=
  match made: table.made with
    | None =>
      match kept: table.broken new with
        | None => table.brokenNone new kept

--| A row an `insertOrChange` saved keeps the rule of that name.
theorem Sql.Table.insertOrChangeKeepsCheck ∀ [state after: db] (table: Sql.Table db row) (name: Text) (new: row)
    (saved: (table.insertOrChange new).apply state = Ok after):
    table.KeepsCheck name new :=
  table.keepsNamed name new (Sql.Table.insertOrChangeKeepsAll new saved)

--| After a saved `insertOrChange` every row keeps the rules, if every row did
--| before.
theorem Sql.Table.insertOrChangeChecked ∀ [table: Sql.Table db row] [state after: db]
    [new: row] (checked: table.Checked state)
    (saved: (table.insertOrChange new).apply state = Ok after):
    table.Checked after :=
  r member =>
    match (table.insertOrChangeRow state after new saved r).forward member with
      | Inl isNew => rewrite isNew then Sql.Table.insertOrChangeKeepsAll new saved
      | Inr (old, _) => checked r old

--| A saved `insertOrChange` keeps the rule.
theorem Sql.Table.Keeps.insertOrChange ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db] [new: row]
    (keeps: table.Keeps rule) (before: rule state)
    (saved: (table.insertOrChange new).apply state = Ok after):
    rule after :=
  match fits: table.insertRefusal new with
    | None =>
      Sql.Table.Keeps.settle keeps before saved (checked => Sql.Table.insertOrChangeChecked [new := new] checked saved)

--| An `insertOrChange` succeeds when nothing is in its way: in a table whose
--| keys are distinct, a row a database can hold, that shares a unique column's
--| value with no row but the one it takes the place of, with every reference
--| present and intact in the state it would leave, is saved, and that state is
--| the answer. The key itself is never in the way. Of a reference to the
--| table's key, [`Sql.Table.insertOrChangeStillThere`] gives `intact`.
theorem Sql.Table.insertOrChangeSucceeds ∀ (table: Sql.Table db row) (state: db) (new: row) (keyed: table.Keyed state)
    (fits: (table.insertOrChange new).refused = None)
    (free: ∀ (unique ∈ table.unique) => ((table.rows state).filter (table.isOther new)).any (unique.clash new) = False)
    (present: ∀ (reference ∈ table.references) => (table.putIn (table.rows state) new).all
      (reference.present ((table.insertOrChange new).does state))
      = True)
    (intact: ∀ (referrer ∈ table.referredBy) => referrer.intact ((table.insertOrChange new).does state) = True):
    (table.insertOrChange new).apply state = Ok ((table.insertOrChange new).does state) :=
  let after := (table.insertOrChange new).does state
  let rows := table.putIn (table.rows state) new
  let refusal: table.insertRefusal new = None := fits
  let others := (table.rows state).filter (table.isOther new)
  let noKey: others.any (table.key.clash new) = False :=
    (List.anyReadsFalse others (table.key.clash new)).backward (r there =>
      let apart := Bool.notTrue _ (List.memFilterElim (table.rows state) (table.isOther new) there).right
      match hit: table.key.clash new r with
        | False => byComputing
        | True => (Bool.falseNotTrue (Eq.trans apart.flipped (table.key.clashFlip new r hit))).impossible)
  let noneTaken := List.findNoneOfMem (unique => !(unique.kept rows)) table.uniques (unique member =>
    let wasKept: unique.kept others = True := unique.keptFilter _ _ (Sql.Table.keyedOn keyed unique member)
    let clear: others.any (unique.clash new) = False := match member with
      | Inl isKey => rewrite <- isKey then noKey
      | Inr listed => free unique listed
    rewrite clear, wasKept)
  let noneMissing :=
    List.findNoneOfMem (reference => !(rows.all (reference.present after))) table.references (reference member =>
      rewrite present reference member)
  let noneUsed := List.findNoneOfMem (referrer => !(referrer.intact after)) table.referredBy (referrer member =>
    rewrite intact referrer member)
  rewrite refusal, noneTaken, noneMissing, noneUsed

--| In a table with no unique column but its key, that refers to none and that
--| none refers to, an `insertOrChange` that isn't refused before sending is
--| saved, while the table is [`Sql.Table.Keyed`]. `only`, `refers` and
--| `referred` are `byComputing` for a table written out.
theorem Sql.Table.insertOrChangeSaves ∀ [table: Sql.Table db row] [state: db] (new: row) (keyed: table.Keyed state)
    (fits: (table.insertOrChange new).refused = None)
    (only: table.unique = [])
    (refers: table.references = [])
    (referred: table.referredBy = []):
    (table.insertOrChange new).apply state = Ok ((table.insertOrChange new).does state) :=
  table.insertOrChangeSucceeds state new keyed fits
    (unique member => (rewrite only at member then member).impossible)
    (reference member => (rewrite refers at member then member).impossible)
    (referrer member => (rewrite referred at member then member).impossible)

--| Rows that point at the table by its key still find their rows after an
--| `insertOrChange`, for the new row has the key of the one it takes the place
--| of: what [`Sql.Table.insertOrChangeSucceeds`] asks of `link.back`. (A
--| `delete` and an `insert` in its place would be `StillUsed`.) `isKey`, that
--| the link is to the table's key, `isTable`, that it is to this table, and
--| `apart`, that the rows that point are of another table, are `byComputing`
--| for tables written out.
theorem Sql.Table.insertOrChangeStillThere ∀ [state: db] (table: Sql.Table db row)
    (link: Sql.Link db from row) (new: row)
    (before: link.back.intact state = True)
    (isKey: table.key = { fields = [link.key] })
    (isTable: ∀ (any: db) => link.targetRows any = table.rows any)
    (apart: ∀ (rows: List row) => link.rows (table.put state rows) = link.rows state):
    link.back.intact ((table.insertOrChange new).does state) = True :=
  let after := (table.insertOrChange new).does state
  let rowsAfter: link.targetRows after = table.putIn (table.rows state) new :=
    rewrite isTable after then table.stored state _
  let still: ∀ (r ∈ link.rows state) => link.present after r = True := r member =>
    let was: link.present state r = True := List.allMember (link.present state) (link.rows state) before r member
    match none: (link.column.write r).isNull with
      | True => byComputing
      | False =>
        let found: (link.targetRows state).any (target => link.key.write target == link.column.write r) = True := was
        let (target, there, points) := (List.anyReads _ _).forward found
        let inTable: target ∈ table.rows state := rewrite isTable state at there then there
        let now: (link.targetRows after).any (target => link.key.write target == link.column.write r) = True :=
          rewrite rowsAfter then
            (List.anyReads _ _).backward
              (match hit: table.key.clash target new with
                | False =>
                  Witness target
                    (Both
                      (Inr (List.memFilterIntro (table.rows state) (table.isOther new) inTable (Bool.notOfFalse _ hit)))
                      points)
                | True =>
                  let same: link.key.write target = link.key.write new := rewrite isKey at hit then cases
                  Witness new (Both (Inl byComputing) (rewrite <- same then points)))
        now
  rewrite apart _ then (List.allReads (link.rows state) (link.present after)).backward still

--| Putting a row in twice is putting it in once, whatever the rows.
theorem Sql.Table.putInTwice ∀ (table: Sql.Table db row) (rows: List row) (new: row)
    [auto present: (table.key.values new).any .isNull = False]:
    table.putIn (table.putIn rows new) new = table.putIn rows new :=
  let itself: table.key.clash new new = True := table.key.clashOfSame new new present byComputing
  let again: (rows.filter (table.isOther new)).filter (table.isOther new) = rows.filter (table.isOther new) :=
    List.filterFilterWithin _ _ rows (r yes => yes)
  rewrite itself, again

--| Settling the rows a table has just been given answers as it did then.
theorem Sql.Table.settleAgain ∀ (table: Sql.Table db row) (state: db) (rows: List row)
    (replaced: table.put (table.put state rows) rows = table.put state rows):
    table.settle (table.put state rows) rows = table.settle state rows :=
  match taken: table.uniques.find (unique => !(unique.kept rows)) with
    | Some _ => byComputing
    | None =>
      match missing: table.references.find (reference => !(rows.all (reference.present (table.put state rows)))) with
        | Some _ => rewrite replaced, missing
        | None =>
          match used: table.referredBy.find (referrer => !(referrer.intact (table.put state rows))) with
            | Some _ => rewrite replaced, missing, replaced, used
            | None => rewrite replaced, missing, replaced, used, replaced

--| **Twice is once.** Saved a second time with nothing written between, an
--| `insertOrChange` is saved again and changes nothing. `replaced`, that
--| putting rows in the model twice leaves the second, is `_ _ _ =>
--| byComputing` for a table that is a field of the model, and `present`, that
--| the key holds no null, is found by computing.
theorem Sql.Table.insertOrChangeTwice ∀ (table: Sql.Table db row) (state after: db) (new: row)
    (saved: (table.insertOrChange new).apply state = Ok after)
    (replaced: ∀ (any: db) (first second: List row) => table.put (table.put any first) second = table.put any second)
    [auto present: (table.key.values new).any .isNull = False]:
    (table.insertOrChange new).apply after = Ok after :=
  let rows := table.putIn (table.rows state) new
  let (is, _) := table.insertOrChangeSaved state after new saved
  let same: table.putIn (table.rows after) new = rows :=
    rewrite table.insertOrChangeRows state after new saved then table.putInTwice (table.rows state) new
  match fit: table.insertRefusal new with
    | None =>
      let first: table.settle state rows = Ok after := saved
      let settles: table.settle after rows = table.settle state rows :=
        rewrite is then table.settleAgain state rows (replaced state rows rows)
      rewrite same, settles then first

--| Rows with each of a list put among them in turn, first to last: what a sync
--| leaves of a table's rows. Of two in the list with one key the last stays.
def Sql.Table.putAllIn (table: Sql.Table db row) (rows news: List row): List row := news.foldLeft rows table.putIn

--| What a list of rows leaves, taken apart: the same as put among no rows, and
--| then the rows that have the key of none of them, as they were.
theorem Sql.Table.putAllInIs ∀ (table: Sql.Table db row) (rows news: List row):
    table.putAllIn rows news = table.putAllIn [] news ++ rows.filter (r => news.all (new => table.isOther new r)) :=
  match news with
    | [] => (List.filterAll _ rows (r there => byComputing)).flipped
    | [new, ..rest] =>
      let keep := (r: row) => rest.all (new => table.isOther new r)
      let split: (table.putIn rows new).filter keep
        = [new].filter keep ++ rows.filter (r => [new, ..rest].all (new => table.isOther new r)) :=
        rewrite <- List.filterFilter (table.isOther new) keep rows then
          List.filterAppend [new] (rows.filter (table.isOther new)) keep
      rewrite table.putAllInIs (table.putIn rows new) rest, table.putAllInIs [new] rest, split then
        (List.appendAssoc _ _ _).flipped

--| Every row that a list leaves is one of the list, or was there.
theorem Sql.Table.putAllInFrom ∀ (table: Sql.Table db row) (rows news: List row):
    ∀ (r ∈ table.putAllIn rows news) => r ∈ news ∨ r ∈ rows :=
  match news with
    | [] => r there => Inr there
    | [new, ..rest] => r there =>
      match table.putAllInFrom (table.putIn rows new) rest r there with
        | Inl later => Inl (Inr later)
        | Inr (Inl same) => Inl (Inl same)
        | Inr (Inr was) => Inr (List.memFilterElim rows (table.isOther new) was).left

--| **A second sync of the same list changes nothing**, whatever the rows
--| before, and with one key in the list twice too: a list of rows put in a
--| second time leaves the rows just as the first did, in the same order.
--| `present` says that no row of the list has a null in its key: `_ _ =>
--| byComputing` for a key that is never null.
--|
--| A loop of [`Sql.Table.insertOrChange`]s, each saved, leaves these rows
--| ([`Sql.Table.insertOrChangeRows`]).
--|
--| Proof idea: what a list leaves is what it leaves alone and then the old
--| rows with no key of the list's (`putAllInIs`). The second time those are
--| the same, for all the first time put there has such a key.
theorem Sql.Table.putAllInTwice ∀ (table: Sql.Table db row) (rows news: List row)
    (present: ∀ (r ∈ news) => (table.key.values r).any .isNull = False):
    table.putAllIn (table.putAllIn rows news) news = table.putAllIn rows news :=
  let keep := (r: row) => news.all (new => table.isOther new r)
  let gone: (table.putAllIn [] news).filter keep = [] := List.filterNone keep _ (r there =>
    match table.putAllInFrom [] news r there with
      | Inl isNew =>
        match kept: keep r with
          | True =>
            let itself: table.isOther r r = False := rewrite table.key.clashOfSame r r (present r isNew) byComputing
            (Bool.falseNotTrue (Eq.trans itself.flipped (List.allMember _ news kept r isNew))).impossible
          | False => byComputing
      | Inr none => none.impossible)
  let again: (rows.filter keep).filter keep = rows.filter keep := List.filterFilterWithin keep keep rows (r yes => yes)
  rewrite table.putAllInIs (table.putAllIn rows news) news,
      table.putAllInIs rows news,
      List.filterAppend _ _ keep,
      gone,
      again

--| What a loop of [`Sql.Table.insertOrChange`]s leaves when those that are
--| `refused` before sending are passed over: the rows that aren't refused, put
--| in one after another, and nothing else changed. The table's keys are still
--| distinct.
--|
--| It is for a table with no unique column but its key, that refers to none and
--| that none refers to, so that nothing else can be refused. `only`, `refers`
--| and `referred` are `byComputing` for a table written out. `same`, that
--| putting back the rows that are there changes nothing, and `replaced`, that of
--| two rows put in the model the second stays, are `_ => byComputing` and `_ _ _
--| => byComputing` for a table that is a field of the model.
theorem Sql.Table.insertOrChangeAll ∀ [table: Sql.Table db row] [state: db] (news: List row) (keyed: table.Keyed state)
    (only: table.unique = [])
    (refers: table.references = [])
    (referred: table.referredBy = [])
    (same: ∀ (any: db) => table.put any (table.rows any) = any)
    (replaced: ∀ (any: db) (first second: List row) => table.put (table.put any first) second = table.put any second):
    news.foldLeft state (state new => (table.insertOrChange new).leaves state)
      = table.put state
        (table.putAllIn (table.rows state) (news.filter (new => (table.insertOrChange new).refused.isNone)))
      ∧ table.Keyed (news.foldLeft state (state new => (table.insertOrChange new).leaves state)) :=
  match news with
    | [] => ((same state).flipped, keyed)
    | [new, ..rest] =>
      match (table.insertOrChange new).refusedOrNot (table.insertOrChangeHonest new) with
        | Inr (refused, left) =>
          rewrite left state, refused then Sql.Table.insertOrChangeAll rest keyed only refers referred same replaced
        | Inl fits =>
          let saved := Sql.Table.insertOrChangeSaves new keyed fits only refers referred
          let still := Sql.Table.insertOrChangeKeyed saved
          let left := (table.insertOrChange new).savedLeaves state _ saved
          let (is, keeps) := Sql.Table.insertOrChangeAll rest still only refers referred same replaced
          rewrite left, fits then
            ((rewrite is, table.insertOrChangeRows state _ new saved then replaced state _ _), keeps)

--| **A second sync of the same list changes nothing, with rows in it that are
--| refused too**: what a loop of [`Sql.Table.insertOrChange`]s leaves, passing
--| over those that are `refused` before sending, a second loop of the same rows
--| leaves as it is. The rest is as for [`Sql.Table.insertOrChangeAll`], and
--| `present`, that no row has a null in its key, is `_ _ => byComputing` for a
--| key that is never null.
--|
--| That a program is such a loop is shown by a `match` on the list and on what
--| each write comes to:
--|
--|     import Std (List, Option, Result, Sql, Text, Fail)
--|
--|     @[sql]
--|     type Refund = { id: Text, status: Text }
--|
--|     type Desk = { refunds: List Refund }
--|
--|     def Refunds.table: Sql.Table Desk Refund := Sql.table .refunds (key := .id)
--|
--|     --| One that the database can't hold is passed over.
--|     def store (refunds: List Refund): {Sql Desk, Fail} () := refunds.forEach (refund =>
--|       match (Refunds.table.insertOrChange refund).save with
--|         | Ok _ => ()
--|         | Err _ => ())
--|
--|     def stored (desk: Desk) (way: Sql.Way) (refunds: List Refund): Desk :=
--|       (Sql.onModel desk way (() => Fail.toResult (() => store refunds))).fst
--|
--|     theorem storedIs ∀ (refunds: List Refund) (desk: Desk) (way: Sql.Way):
--|         stored desk way refunds
--|           = refunds.foldLeft desk (desk refund => (Refunds.table.insertOrChange refund).leaves desk) :=
--|       match refunds with
--|         | [] => byComputing
--|         | [refund, ..rest] =>
--|           match (Refunds.table.insertOrChange refund).apply desk with
--|             | Ok after => storedIs rest after way
--|             | Err _ => storedIs rest desk way
--|
--|     theorem twice ∀ (refunds: List Refund) (desk: Desk) (way later: Sql.Way) (keyed: Refunds.table.Keyed desk):
--|         stored (stored desk way refunds) later refunds = stored desk way refunds :=
--|       rewrite storedIs refunds desk way, storedIs refunds _ later then
--|         Sql.Table.insertOrChangeAllTwice refunds keyed byComputing byComputing byComputing (_ => byComputing)
--|           (_ _ _ => byComputing)
--|           (_ _ => byComputing)
theorem Sql.Table.insertOrChangeAllTwice ∀ [table: Sql.Table db row] [state: db]
    (news: List row) (keyed: table.Keyed state)
    (only: table.unique = [])
    (refers: table.references = [])
    (referred: table.referredBy = [])
    (same: ∀ (any: db) => table.put any (table.rows any) = any)
    (replaced: ∀ (any: db) (first second: List row) => table.put (table.put any first) second = table.put any second)
    (present: ∀ (new ∈ news) => (table.key.values new).any .isNull = False):
    news.foldLeft (news.foldLeft state (state new => (table.insertOrChange new).leaves state)) (state new =>
      (table.insertOrChange new).leaves state)
      = news.foldLeft state (state new => (table.insertOrChange new).leaves state) :=
  let fits := (new: row) => (table.insertOrChange new).refused.isNone
  let (once, still) := Sql.Table.insertOrChangeAll news keyed only refers referred same replaced
  let (twice, _) := Sql.Table.insertOrChangeAll news still only refers referred same replaced
  rewrite twice,
      once,
      table.stored state _,
      table.putAllInTwice (table.rows state) (news.filter fits) (new there =>
        present new (List.memFilterElim news fits there).left) then
    replaced state _ _

test "Sql: a row put in is added, or takes the place of the one with its key, and the others stay" :=
  let table := Sql.Example.table
  let rows := [{ a = 1, b = Some 4 }, { a = 2, b = None }]
  (table.insertOrChange { a = 3, b = Some 5 }).apply rows == Ok [{ a = 3, b = Some 5 }, ..rows]
    ∧ (table.insertOrChange { a = 2, b = Some 5 }).apply rows == Ok [{ a = 2, b = Some 5 }, { a = 1, b = Some 4 }]
    ∧ (table.insertOrChange { a = 1, b = Some 4 }).apply rows == Ok rows
    ∧ (table.insertOrChange { a = 2, b = Some 4 }).apply rows == Err (Taken "pairs")
    ∧ (table.insertOrChange { a = 3, b = Some 4 }).apply rows == Err (Taken "pairs")

test "Sql: putting a row in is one statement, after the question whether a unique value is another row's" :=
  (Sql.Example.table.insertOrChange { a = 1, b = Some 7 }).steps
    == [
      {
        statement = {
          text = "select \"a\", \"b\" from \"pairs\" where (\"b\" = $1) and ((\"a\" = $2) is not true)",
          values = [Whole 7, Whole 1]
        },
        atRows = Some (1, Taken "pairs")
      },
      {
        statement = {
          text = "insert into \"pairs\" (\"a\", \"b\") values ($1, $2) on conflict (\"a\") do update set \"b\" = excluded.\"b\"",
          values = [Whole 1, Whole 7]
        }
      }
    ]

test "Sql: a key of two columns, and a row that is all key" :=
  let last := (table: Sql.Table (List Sql.Example.Pair) Sql.Example.Pair) =>
    (table.insertOrChange { a = 1, b = Some 7 }).steps.map .statement.text
  let both := { Sql.Example.table | key = Sql.uniqueAll (Sql.Example.a, Sql.Example.b), unique = [] }
  last both == ["insert into \"pairs\" (\"a\", \"b\") values ($1, $2) on conflict (\"a\", \"b\") do nothing"]
    ∧ (both.insertOrChange { a = 1, b = Some 7 }).apply [{ a = 1, b = Some 7 }, { a = 1, b = Some 8 }]
      == Ok [{ a = 1, b = Some 7 }, { a = 1, b = Some 8 }]
    -- A null is no one's key, so the row is one more.
    ∧ (both.insertOrChange { a = 1, b = None }).apply [{ a = 1, b = None }]
      == Ok [{ a = 1, b = None }, { a = 1, b = None }]

test "Sql: a row that can't be put in is refused before anything is sent" :=
  let past := Sql.Example.table.insertOrChange { a = 1, b = Some 9223372036854775808 }
  let numbered := (Sql.Example.table.withMade Sql.Example.a).insertOrChange { a = 1, b = None }
  past.refused == Some (CantHold "pairs" "b" Sql.Unheld.OutsideBigint)
    ∧ past.steps.isEmpty
    ∧ past.apply [] == Err (CantHold "pairs" "b" Sql.Unheld.OutsideBigint)
    ∧ numbered.refused == Some (IsMade "pairs" "a")
    ∧ numbered.steps.isEmpty

test "Sql: a list put in twice leaves what it left once, the last of two with one key" :=
  let table := Sql.Example.table
  let news := [{ a = 1, b = Some 4 }, { a = 2, b = None }, { a = 1, b = Some 5 }]
  let once := table.putAllIn [{ a = 2, b = Some 9 }, { a = 3, b = None }] news
  once == [{ a = 1, b = Some 5 }, { a = 2, b = None }, { a = 3, b = None }] ∧ table.putAllIn once news == once
