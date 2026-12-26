-- What may be leaned on of an insert whose number the database makes
-- (`Sql/Made.sw`). Each is about every outcome a database may give
-- (`Sql.Add.Allows`), so none leans on which number was made.

--| With a number no row has, an add comes to an outcome a database may
--| give.
theorem Sql.Add.numberedAllowed ∀ (add: Sql.Add db) (key: Nat) (state: db)
    (fresh: add.fresh state key = True):
    add.Allows state (add.numbered key state) :=
  match did: add.apply key state with
    | Ok after => Both fresh did
    | Err clash => Witness key (Both fresh did)

--| And every outcome a database may give is one of those.
theorem Sql.Add.allowedNumbered ∀ (add: Sql.Add db) (state: db)
    (outcome: Result (Nat, db) Sql.Clash) (allowed: add.Allows state outcome):
    ∃ (key: Nat) => add.fresh state key = True ∧ add.numbered key state = outcome :=
  match outcome with
    | Ok (key, after) => Witness key (Both allowed.left (Eq.cong (r => r.map (after => (key, after))) allowed.right))
    | Err clash =>
      match allowed with
        | Witness key (Both fresh refused) =>
          Witness key (Both fresh (Eq.cong (r => r.map (after => (key, after))) refused))

--| The model's outcome when run is one a database may give, whichever
--| gap it leaves.
theorem Sql.Add.runAllowed ∀ (add: Sql.Add db) (gap: Nat) (state: db): add.Allows state (add.run gap state) :=
  add.numberedAllowed (add.above state + gap) state (add.aboveFresh state gap)

--| A fresh number is no row's.
theorem Sql.Made.freshMeans ∀ (made: Sql.Made db row) (state: db) (key: Nat)
    (fresh: made.fresh state key = True) (r: row)
    (member: r ∈ made.table.rows state):
    made.column.get r ≠ key :=
  same =>
    let none :=
      (List.anyReadsFalse (made.table.rows state) (r => made.column.get r == key)).forward
        (Bool.notTrue _ fresh)
        r
        member
    Bool.falseNotTrue (rewrite <- none, same then DecEq.refl key)

--| An add that was saved put the new row, with a number no row had, in
--| its table and changed nothing else, and the table's keys are still
--| distinct.
theorem Sql.Made.insertSaved ∀ (made: Sql.Made db row) (make: Nat → row) (state after: db)
    (key: Nat) (allowed: (made.insert make).Allows state (Ok (key, after))):
    made.fresh state key = True
      ∧ after = made.table.put state [made.row make key, ..made.table.rows state]
      ∧ made.table.sound after = True :=
  let saved: (made.insert make).apply key state = Ok after := allowed.right
  match declared: made.table.isMade made.column.name with
    | True =>
      match ever: made.broken make with
        | None =>
          match fit: made.table.columns.find (field => !(field.fits (made.row make key))) with
            | None =>
              match kept: made.table.broken (made.row make key) with
                | None =>
                  Both allowed.left
                    (made.table.settleSaved state after [made.row make key, ..made.table.rows state] saved)
                | Some clash =>
                  match settled: made.table.settle state [made.row make key, ..made.table.rows state] with
                    | Ok _ => cases

--| After a saved add the table holds the new row and the rows it had.
theorem Sql.Made.insertRows ∀ (made: Sql.Made db row) (make: Nat → row) (state after: db)
    (key: Nat) (allowed: (made.insert make).Allows state (Ok (key, after))):
    made.table.rows after = [made.row make key, ..made.table.rows state] :=
  rewrite (made.insertSaved make state after key allowed).right.left then
    made.table.stored state [made.row make key, ..made.table.rows state]

--| A saved add leaves the rest of the model as it was: `other` is any
--| part the table's rows aren't in, which `apart` says (`rows =>
--| byComputing` for another table of a record of tables).
theorem Sql.Made.insertKeeps ∀ (made: Sql.Made db row) (make: Nat → row) (state after: db) (key: Nat) (other: db → part)
    (apart: ∀ (rows: List row) => other (made.table.put state rows) = other state)
    (allowed: (made.insert make).Allows state (Ok (key, after))):
    other after = other state :=
  rewrite (made.insertSaved make state after key allowed).right.left then apart _

--| The number a saved add made is no earlier row's.
theorem Sql.Made.insertNew ∀ (made: Sql.Made db row) (make: Nat → row) (state after: db) (key: Nat)
    (allowed: (made.insert make).Allows state (Ok (key, after))) (r: row)
    (member: r ∈ made.table.rows state):
    made.column.get r ≠ key :=
  made.freshMeans state key allowed.left r member

--| An add and a write together are saved only if each was: the add on
--| the state before, with the same number, and the write on what the add
--| left.
theorem Sql.Add.thenSaved ∀ (add: Sql.Add db) (next: Nat → Sql.Write db) (state after: db)
    (key: Nat) (allowed: (add.then next).Allows state (Ok (key, after))):
    ∃ (middle: db) => add.Allows state (Ok (key, middle)) ∧ (next key).apply middle = Ok after :=
  let saved: (add.apply key state).flatMap (next key).apply = Ok after := allowed.right
  match added: add.apply key state with | Ok middle => Witness middle (Both (Both allowed.left byComputing) saved)

--| An add and a write together are refused only for a cause one of them
--| had, with some number no row had: the add, or the write on what the
--| add would have left.
theorem Sql.Add.thenRefused ∀ (add: Sql.Add db) (next: Nat → Sql.Write db) (state: db)
    (clash: Sql.Clash) (allowed: (add.then next).Allows state (Err clash)):
    add.Allows state (Err clash)
      ∨ (∃ (key: Nat) (middle: db) => add.Allows state (Ok (key, middle)) ∧ (next key).apply middle = Err clash) :=
  match allowed with
    | Witness key (Both fresh refused) =>
      let both: (add.apply key state).flatMap (next key).apply = Err clash := refused
      match added: add.apply key state with
        | Err first => Inl (Witness key (Both fresh both))
        | Ok middle => Inr (Witness key (Witness middle (Both (Both fresh byComputing) both)))

--| A write and an add together are saved only if each was: the write on
--| the state before, and the add on what the write left, where its
--| number was no row's.
theorem Sql.Write.thenAddSaved ∀ (write: Sql.Write db) (add: Sql.Add db) (state after: db)
    (key: Nat) (allowed: (write.thenAdd add).Allows state (Ok (key, after))):
    ∃ (middle: db) => write.apply state = Ok middle ∧ add.Allows middle (Ok (key, after)) :=
  let fresh: (write.thenAdd add).fresh state key = True := allowed.left
  let saved: (write.thenAdd add).apply key state = Ok after := allowed.right
  match one: write.refused with
    | None =>
      match other: add.refused with
        | None =>
          match did: write.apply state with
            | Ok middle => Witness middle (Both byComputing (Both fresh saved))

--| The state after a saved add is `does` of the number and the state
--| before: the first step of a proof about one, as
--| [`Sql.Write.savedIs`] is of a write. The number is `fresh`
--| (`allowed.left`).
theorem Sql.Add.savedIs ∀ (add: Sql.Add db) (state: db) (key: Nat)
    (after: db) (allowed: add.Allows state (Ok (key, after))):
    after = add.does key state :=
  add.saves key state after allowed.right
