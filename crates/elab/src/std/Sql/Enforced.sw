-- What a table's declaration promises, as one fact (`Sql.Table.Enforced`), and
-- how a rule is kept by every write of a table, proved once for the table
-- (`Sql.Table.Keeps`). A file of its own, so that only the proofs that use it
-- load it.
namespace Sql

--| That something holds of each element, written out as one `∧` for each.
def Sql.Table.Each (holds: a → Prop): List a → Prop
  | [] => Unit
  | [x, ..rest] => holds x ∧ Sql.Table.Each holds rest

--| What holds of every element holds of each.
theorem Sql.Table.eachOf ∀ (holds: a → Prop) (xs: List a) (all: ∀ (x ∈ xs) => holds x): Sql.Table.Each holds xs :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => (all x (Inl byComputing), Sql.Table.eachOf holds rest (y member => all y (Inr member)))

--| What holds of each holds of any one of them.
theorem Sql.Table.eachIs ∀ (holds: a → Prop) (xs: List a)
    (each: Sql.Table.Each holds xs) (x: a)
    (member: x ∈ xs):
    holds x :=
  match xs with
    | [_, ..rest] =>
      match member with
        | Inl isIt => rewrite <- isIt then each.left
        | Inr later => Sql.Table.eachIs holds rest each.right x later

--| Whether these rows keep the table's own rules (`.withCheck`).
def Sql.Table.checksHold (table: Sql.Table db row) (rows: List row): Bool := rows.all (r => table.checks.all (.holds r))

--| Each reference of the table (`.refersBy`) points at a row that is there, or
--| is null: a line's order exists. [`Sql.Table.pointsAt`] gives the row.
def Sql.Table.Linked (table: Sql.Table db row) (state: db): Prop :=
  Sql.Table.Each (reference => (table.rows state).all (reference.present state) = True) table.references

--| **What the table declares is true**: its keys are distinct
--| ([`Sql.Table.Keyed`]), every row keeps the table's own rules
--| ([`Sql.Table.Checked`]), and each reference points at a row
--| ([`Sql.Table.Linked`]). Written once for each table in a rule on the model,
--|
--|     def Shop.Sound (shop: Shop): Prop := Orders.table.Enforced shop ∧ Lines.table.Enforced shop
--|
--| it is all that the database enforces by itself, and every saved write keeps
--| it ([`Sql.Table.Keeps`]). `sound.left.keyed`, `.checked` and `.linked` are
--| the three, for the laws that ask for one.
def Sql.Table.Enforced (table: Sql.Table db row) (state: db): Prop :=
  table.Keyed state ∧ table.checksHold (table.rows state) = True ∧ table.Linked state

--| Its keys are distinct, as [`Sql.Table.sameRow`] asks.
theorem Sql.Table.Enforced.keyed ∀ [table: Sql.Table db row] [state: db] (enforced: table.Enforced state):
    table.Keyed state :=
  enforced.left

--| Its rows keep its rules, as [`Sql.Table.rowKeeps`] asks.
theorem Sql.Table.Enforced.checked ∀ [table: Sql.Table db row] [state: db] (enforced: table.Enforced state):
    table.Checked state :=
  (List.allReads (table.rows state) (r => table.checks.all (.holds r))).forward enforced.right.left

--| Its references point at rows, as [`Sql.Table.pointsAt`] asks.
theorem Sql.Table.Enforced.linked ∀ [table: Sql.Table db row] [state: db] (enforced: table.Enforced state):
    table.Linked state :=
  enforced.right.right

--| What a write tested before `new` became the table's rows: the keys, the
--| table's own rules, its references, and the references of other tables to it.
--| `after` is the model with them.
def Sql.Table.Settled (table: Sql.Table db row) (state: db) (new: List row) (after: db): Prop :=
  table.uniques.all (.kept new) = True
    ∧ (table.checksHold (table.rows state) = True → table.checksHold new = True)
    ∧ Sql.Table.Each (reference => new.all (reference.present after) = True) table.references
    ∧ Sql.Table.Each (referrer => referrer.intact after = True) table.referredBy

--| **Every saved write of the table keeps the rule.** Prove it once for each
--| table the service writes, and each write is then a word:
--|
--|     theorem linesKeep: Lines.table.Keeps Shop.Sound := _ _ _ _ => auto
--|
--|     theorem newLineSound …: after.Sound := linesKeep.add before done
--|
--| The law for a write has the write's own name, and is given what the write
--| was: for `Lines.table.delete .order (Sql.is id)` it is `linesKeep.delete
--| .order (Sql.is id) before done`, and for `Jobs.table.set [Sql.to .done True]
--| .id (Sql.is id)` it is `jobsKeep.set _ .id (Sql.is id) before done`, `_`
--| being the changes. An add needs neither (`.add`), nor a loop of adds
--| (`.addEach`). Of two writes in one, [`Sql.Write.thenSaved`] says that each
--| was saved.
--|
--| `auto` proves it for a rule made of [`Sql.Table.Enforced`]. It is false,
--| and refused, if a table points at this one and this one doesn't say so
--| (`.referredToBy`): a delete would then leave rows that point at nothing. For
--| a rule of another kind the four are the model before, the table's rows after
--| the write, that the rule held, and what the write tested
--| ([`Sql.Table.Settled`]). For a table the rule says nothing of, it is
--| `_ _ before _ => before`, or `before`'s fields again when the rule is a
--| record. A rule that not every write of the table keeps, such as "no more
--| tickets than seats", needs a theorem for each write.
def Sql.Table.Keeps (table: Sql.Table db row) (rule: db → Prop): Prop :=
  ∀ (state: db) (new: List row) => rule state
    → table.Settled state new (table.put state new)
    → rule (table.put state new)

--| Rows that were settled are the table's, and passed each test.
theorem Sql.Table.settledBy ∀ (table: Sql.Table db row) (state after: db) (new: List row)
    (saved: table.settle state new = Ok after) (checks: table.Checked state → table.Checked after):
    after = table.put state new ∧ table.Settled state new (table.put state new) :=
  let is := table.settleIs state after new saved
  let rows: table.rows after = new := rewrite is then table.stored state new
  let checked: table.checksHold (table.rows state) = True → table.checksHold new = True := before =>
    (List.allReads new (r => table.checks.all (.holds r))).backward (r member =>
      checks
        ((List.allReads (table.rows state) (r => table.checks.all (.holds r))).forward before)
        r
        (rewrite rows then member))
  match taken: table.uniques.find (unique => !(unique.kept new)) with
    | None =>
      match missing: table.references.find (reference => !(new.all (reference.present (table.put state new)))) with
        | None =>
          match used: table.referredBy.find (referrer => !(referrer.intact (table.put state new))) with
            | None => (
              is,
              (List.allReads table.uniques (.kept new)).backward (unique listed =>
                Bool.notFalse _ (List.findNoneFails table.uniques _ taken unique listed)),
              checked,
              Sql.Table.eachOf _ _ (reference listed =>
                Bool.notFalse _ (List.findNoneFails table.references _ missing reference listed)),
              Sql.Table.eachOf _ _ (referrer listed =>
                Bool.notFalse _ (List.findNoneFails table.referredBy _ used referrer listed))
            )

--| For the laws of each write: a settle that was saved keeps the rule.
theorem Sql.Table.Keeps.settle ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db] [new: List row]
    (keeps: table.Keeps rule) (before: rule state)
    (saved: table.settle state new = Ok after) (checks: table.Checked state → table.Checked after):
    rule after :=
  let (is, settled) := table.settledBy state after new saved checks
  rewrite is then keeps state new before settled

--| A saved `add` keeps the rule, whatever number the database made.
theorem Sql.Table.Keeps.add ∀ [table: Sql.Table db row] [rule: db → Prop] [make: Nat → row] [state after: db] [key: Nat]
    (keeps: table.Keeps rule) (before: rule state) (saved: (table.add make).Allows state (Ok (key, after))):
    rule after :=
  let checks: table.Checked state → table.Checked after := checked => Sql.Table.addChecked checked saved
  match numbered: table.made with
    | None => cases
    | Some column =>
      let made: Sql.Made db row := { table, column }
      let does: (made.insert make).apply key state = Ok after := saved.right
      match declared: table.isMade column.name with
        | True =>
          match ever: made.broken make with
            | None =>
              match fit: table.columns.find (field => !(field.fits (made.row make key))) with
                | None =>
                  match kept: table.broken (made.row make key) with
                    | None => Sql.Table.Keeps.settle keeps before does checks
                    | Some _ =>
                      match settled: table.settle state [made.row make key, ..table.rows state] with
                        | Ok _ => cases

--| A saved add for each of a list keeps the rule: what
--| [`Sql.Within.forEachAdds`] hands to the end of the proof.
theorem Sql.Table.Keeps.addEach ∀ [table: Sql.Table db row] [rule: db → Prop] [make: x → Nat → row] [state after: db]
    [keys: List Nat] [xs: List x] (keeps: table.Keeps rule) (before: rule state)
    (saved: Sql.Add.AllowsAll (xs.map (one => table.add (make one))) state (Ok (keys, after))):
    rule after :=
  match xs with
    | [] => rewrite saved.right then before
    | [one, ..others] =>
      match keys with
        | [key, ..later] =>
          let (middle, first, more) := saved
          Sql.Table.Keeps.addEach [make := make] [xs := others] keeps (Sql.Table.Keeps.add keeps before first) more

--| A saved `insert` keeps the rule.
theorem Sql.Table.Keeps.insert ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db] (keeps: table.Keeps rule)
    (new: row) (before: rule state)
    (saved: (table.insert new).apply state = Ok after):
    rule after :=
  match fits: table.insertRefusal new with
    | None => Sql.Table.Keeps.settle keeps before saved (checked => Sql.Table.insertChecked new checked saved)

--| A saved `change` keeps the rule.
theorem Sql.Table.Keeps.change ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db] (keeps: table.Keeps rule)
    (new: row) (before: rule state)
    (saved: (table.change new).apply state = Ok after):
    rule after :=
  match fits: table.changeRefusal new with
    | None => Sql.Table.Keeps.settle keeps before saved (checked => Sql.Table.changeChecked new checked saved)

--| A saved `setThat` keeps the rule.
theorem Sql.Table.Keeps.setThat ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db]
    (keeps: table.Keeps rule) (changes: List (Sql.Change row)) (condition: Sql.Condition row) (before: rule state)
    (saved: (table.setThat changes condition).apply state = Ok after):
    rule after :=
  let checks: table.Checked state → table.Checked after := checked =>
    Sql.Table.setThatChecked [changes := changes] condition checked saved
  match fits: table.setRefusal changes with
    | None =>
      match breaks: table.setBreaks changes condition (table.rows state) with
        | None => Sql.Table.Keeps.settle keeps before saved checks

--| A saved `set` keeps the rule.
theorem Sql.Table.Keeps.set ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db] (keeps: table.Keeps rule)
    (changes: List (Sql.Change row)) (of: FieldOf row a) (check: Sql.Test a) (before: rule state)
    (saved: (table.set changes of check).apply state = Ok after):
    rule after :=
  Sql.Table.Keeps.setThat keeps changes (check.on of) before saved

--| A saved `deleteThat` keeps the rule.
theorem Sql.Table.Keeps.deleteThat ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db]
    (keeps: table.Keeps rule) (condition: Sql.Condition row) (before: rule state)
    (saved: (table.deleteThat condition).apply state = Ok after):
    rule after :=
  Sql.Table.Keeps.settle keeps before saved (checked => Sql.Table.deleteThatChecked condition checked saved)

--| A saved `delete` keeps the rule.
theorem Sql.Table.Keeps.delete ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db] (keeps: table.Keeps rule)
    (of: FieldOf row a) (check: Sql.Test a) (before: rule state)
    (saved: (table.delete of check).apply state = Ok after):
    rule after :=
  Sql.Table.Keeps.deleteThat keeps (check.on of) before saved

--| A saved `changeExisting` keeps the rule.
theorem Sql.Table.Keeps.changeExisting ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db]
    (keeps: table.Keeps rule) (new: row) (before: rule state)
    (saved: (table.changeExisting new).apply state = Ok after):
    rule after :=
  Sql.Table.Keeps.change keeps new before (table.findingSaved _ (table.change new) state after saved).left

--| A saved `setExisting` keeps the rule.
theorem Sql.Table.Keeps.setExisting ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db]
    (keeps: table.Keeps rule) (changes: List (Sql.Change row)) (of: FieldOf row a)
    (check: Sql.Test a) (before: rule state)
    (saved: (table.setExisting changes of check).apply state = Ok after):
    rule after :=
  Sql.Table.Keeps.setThat keeps changes
    (check.on of)
    before
    (table.findingSaved (check.on of).holds (table.setThat changes (check.on of)) state after saved).left

--| A saved `deleteExisting` keeps the rule.
theorem Sql.Table.Keeps.deleteExisting ∀ [table: Sql.Table db row] [rule: db → Prop] [state after: db]
    (keeps: table.Keeps rule) (of: FieldOf row a) (check: Sql.Test a) (before: rule state)
    (saved: (table.deleteExisting of check).apply state = Ok after):
    rule after :=
  Sql.Table.Keeps.deleteThat keeps
    (check.on of)
    before
    (table.findingSaved (check.on of).holds (table.deleteThat (check.on of)) state after saved).left

--| That a table's references hold this one, found by looking.
type Sql.Table.Refers (db: Type) (row: Type) (reference: Sql.Reference db row)
    (all: List (Sql.Reference db row)): Prop = { listed: reference ∈ all }

--| It is the first.
instance Sql.Table.refersFirst [reference: Sql.Reference db row] [rest: List (Sql.Reference db row)]:
    Decidable (Sql.Table.Refers db row reference [reference, ..rest]) :=
  { holds = True, sound = yes => { listed = Inl byComputing }, complete = given => byComputing }

--| It is the second.
instance Sql.Table.refersSecond [reference first: Sql.Reference db row] [rest: List (Sql.Reference db row)]:
    Decidable (Sql.Table.Refers db row reference [first, reference, ..rest]) :=
  { holds = True, sound = yes => { listed = Inr (Inl byComputing) }, complete = given => byComputing }

--| Two things that are one, such as a column and the column of a link, found
--| by computing both.
type Sql.Table.Same (a: Type) (one: a) (other: a): Prop = { is: one = other }

instance Sql.Table.decSame [a: Type] [x: a]: Decidable (Sql.Table.Same a x x) :=
  { holds = True, sound = yes => { is = byComputing }, complete = given => byComputing }

--| A row whose reference isn't null goes with a row of the target.
--| [`Sql.Table.pointsAt`] says it with the two columns.
theorem Sql.Table.pointsAtRow ∀ [state: db] [r: from] (table: Sql.Table db from)
    (link: Sql.Link db from to) (linked: table.Linked state)
    (member: r ∈ table.rows state)
    (points: (link.column.write r).isNull = False)
    [auto refers: Sql.Table.Refers db from link.out table.references]:
    ∃ (other ∈ link.targetRows state) => link.toTarget.matches r other = True :=
  let all := Sql.Table.eachIs _ table.references linked link.out refers.listed
  let present: link.present state r = True := List.allMember (link.present state) (table.rows state) all r member
  let alone: Sql.Link db from to := { link | rows = _ => [r] }
  alone.intactFinds state (rewrite present) r (Inl byComputing) points

--| **The row that a reference points at**: every line's order is there.
--|
--|     let (order, there, isIts) := Lines.table.pointsAt Shop.orderOf .order .id sound.right.linked inLines
--|
--| gives `order ∈ shop.orders` and `order.id = line.order`. `column` and `key`
--| are the two of the link. For a column that may be null,
--| [`Sql.Table.pointsAtSome`].
theorem Sql.Table.pointsAt ∀ [auto stored: Sql.Stored a] [state: db] [r: from] (table: Sql.Table db from)
    (link: Sql.Link db from to) (column: FieldOf from a) (key: FieldOf to a) (linked: table.Linked state)
    (member: r ∈ table.rows state)
    [auto refers: Sql.Table.Refers db from link.out table.references]
    [auto isColumn: Sql.Table.Same (Sql.Field from) link.column (Sql.field column)]
    [auto isKey: Sql.Table.Same (Sql.Field to) link.key (Sql.field key)]
    [auto points: (link.column.write r).isNull = False]:
    ∃ (other ∈ link.targetRows state) => key.get other = column.get r :=
  let (other, there, together) := table.pointsAtRow link linked member points
  let matches: Sql.On.matches { left = Sql.field column, right = Sql.field key } r other = True :=
    rewrite <- isColumn.is, <- isKey.is then together
  (other, there, Sql.matchesSound column key r other matches)

--| The row that a reference points at, of a column that may be null: a job's
--| mechanic, when it has one. `some` says that it isn't null here, and what it
--| holds.
theorem Sql.Table.pointsAtSome ∀ [auto plain: Sql.Plain a] [auto stored: Sql.Stored a] [state: db] [r: from] [x: a]
    (table: Sql.Table db from) (link: Sql.Link db from to) (column: FieldOf from (Option a))
    (key: FieldOf to a) (linked: table.Linked state)
    (member: r ∈ table.rows state)
    (some: column.get r = Some x)
    [auto refers: Sql.Table.Refers db from link.out table.references]
    [auto isColumn: Sql.Table.Same (Sql.Field from) link.column (Sql.field column)]
    [auto isKey: Sql.Table.Same (Sql.Field to) link.key (Sql.field key)]
    [auto alike: Sql.Table.Same Sql.Value (plain.write x) (stored.write x)]
    [auto present: (plain.write x).isNull = False]:
    ∃ (other ∈ link.targetRows state) => key.get other = x :=
  let holds: (Sql.field column).write r = plain.write x := rewrite some
  let (other, there, together) := table.pointsAtRow link linked member (rewrite isColumn.is, holds then present)
  let matches: Sql.On.matches { left = Sql.field column, right = Sql.field key } r other = True :=
    rewrite <- isColumn.is, <- isKey.is then together
  let same: stored.write (key.get other) = stored.write x := calc stored.write (key.get other)
    _ = (Sql.field column).write r := DecEq.sound (Bool.andRight matches)
    _ = plain.write x := holds
    _ = stored.write x := alike.is
  let read := stored.back (key.get other)
  (other, there, Result.okInjective (Eq.trans (rewrite same at read then read).flipped (stored.back x)))
