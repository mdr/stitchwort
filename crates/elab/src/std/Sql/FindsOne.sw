-- Reads that find at most one row, whatever the table holds, because their
-- conditions fix every column of its key, of a `.withUnique` column or of a
-- `.withUniqueAll` group. That a read is one is found by looking at its
-- conditions, so a law about such a read is used the same way for all three.
-- The laws are in Sql/ReadAgain.sw.
--
-- What is looked at is the rows that the read means on the model,
-- `(table.rows state).filter …` with a `filter` for each condition, and not the
-- query, for the rows are what a proof still has once a handler's read has
-- been worked out.
namespace Sql

--| That these rows all have one value in a column, and not a null: what
--| `.whereIs of x` leaves, for the column of `of`.
type Sql.Table.Alike (row: Type) (rows: List row) (field: Sql.Field row): Prop = {
  alike: ∀ (a b ∈ rows) => (field.write a).isNull = False ∧ field.write a = field.write b
}

--| A row that `Sql.is x` passes has no null in the column, whatever `x` is: SQL's
--| `=` is never true of a null.
theorem Sql.isPresent ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] (of: FieldOf row a) (x: a) (r: row)
    (passes: ((Sql.is x).on of).holds r = True):
    (stored.write (of.get r)).isNull = False :=
  match null: (stored.write (of.get r)).isNull with | False => byComputing

--| The rows that `.whereIs of x` keeps are alike in the column of `of`. That
--| holds of `x = None` too: none is kept then, though many may have a null there.
theorem Sql.Table.alikeByIs ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] (rows: List row)
    (of: FieldOf row a) (x: a):
    Sql.Table.Alike row (rows.filter ((Sql.is x).on of).holds) (Sql.field of) :=
  {
    alike = a inA b inB =>
      let (_, isA) := List.memFilterElim _ _ inA
      let (_, isB) := List.memFilterElim _ _ inB
      let same: of.get a = of.get b := Eq.trans (Sql.isSound of x a isA) (Sql.isSound of x b isB).flipped
      (Sql.isPresent of x a isA, Eq.cong stored.write same)
  }

--| By a condition before the last.
instance Sql.Table.decAlikeBefore [rows: List row] [keep: row → Bool] [field: Sql.Field row]
    [auto before: Sql.Table.Alike row rows field]:
    Decidable (Sql.Table.Alike row (rows.filter keep) field) :=
  {
    holds = True,
    sound = yes =>
      { alike = a inA b inB => before.alike a (List.memFilterElim _ _ inA).left b (List.memFilterElim _ _ inB).left },
    complete = given => byComputing
  }

--| By a condition before the last two. `decAlikeBefore` twice says the same: this
--| keeps a read with several conditions within the depth that `auto` looks to.
instance Sql.Table.decAlikeBeforeTwo [rows: List row] [keep more: row → Bool] [field: Sql.Field row]
    [auto before: Sql.Table.Alike row rows field]:
    Decidable (Sql.Table.Alike row ((rows.filter keep).filter more) field) :=
  {
    holds = True,
    sound = yes =>
      {
        alike = a inA b inB =>
          let (keptA, _) := List.memFilterElim _ _ inA
          let (keptB, _) := List.memFilterElim _ _ inB
          before.alike a (List.memFilterElim _ _ keptA).left b (List.memFilterElim _ _ keptB).left
      },
    complete = given => byComputing
  }

--| By the last condition.
instance Sql.Table.decAlikeLast [auto stored: Sql.Stored a] [auto eq: DecEq a] [rows: List row]
    [of: FieldOf row a] [x: a]:
    Decidable (Sql.Table.Alike row (rows.filter ((Sql.is x).on of).holds) (Sql.field of)) :=
  { holds = True, sound = yes => Sql.Table.alikeByIs rows of x, complete = given => byComputing }

--| That these rows are alike in each of the columns.
type Sql.Table.AllAlike (row: Type) (rows: List row) (fields: List (Sql.Field row)): Prop = {
  alike: ∀ (a b ∈ rows) => (fields.map (.write a)).any .isNull = False ∧ fields.map (.write a) = fields.map (.write b)
}

--| There is none.
instance Sql.Table.decAlikeNone [rows: List row]: Decidable (Sql.Table.AllAlike row rows []) := {
  holds = True,
  sound = yes => { alike = a inA b inB => (byComputing, byComputing) },
  complete = given => byComputing
}

--| The first, and each after it.
instance Sql.Table.decAlikeEach [rows: List row] [field: Sql.Field row] [rest: List (Sql.Field row)]
    [auto first: Sql.Table.Alike row rows field]
    [auto later: Sql.Table.AllAlike row rows rest]:
    Decidable (Sql.Table.AllAlike row rows [field, ..rest]) :=
  {
    holds = True,
    sound = yes =>
      {
        alike = a inA b inB =>
          let (present, same) := first.alike a inA b inB
          let (allPresent, allSame) := later.alike a inA b inB
          (rewrite present then allPresent, rewrite same, allSame)
      },
    complete = given => byComputing
  }

--| That these rows are alike in all the columns of one of the keys.
type Sql.Table.KeyAlike (row: Type) (rows: List row) (uniques: List (Sql.Unique row)): Prop = {
  one: ∃ (unique ∈ uniques) => Sql.Table.AllAlike row rows unique.fields
}

--| Of a key after the first.
instance Sql.Table.decKeyAlikeLater [rows: List row] [unique: Sql.Unique row] [rest: List (Sql.Unique row)]
    [auto later: Sql.Table.KeyAlike row rows rest]:
    Decidable (Sql.Table.KeyAlike row rows [unique, ..rest]) :=
  {
    holds = True,
    sound = yes =>
      { one = match later.one with | Witness found (Both listed all) => Witness found (Both (Inr listed) all) },
    complete = given => byComputing
  }

--| Of the first key.
instance Sql.Table.decKeyAlikeFirst [rows: List row] [unique: Sql.Unique row] [rest: List (Sql.Unique row)]
    [auto all: Sql.Table.AllAlike row rows unique.fields]:
    Decidable (Sql.Table.KeyAlike row rows [unique, ..rest]) :=
  {
    holds = True,
    sound = yes => { one = Witness unique (Both (Inl byComputing) all) },
    complete = given => byComputing
  }

--| That these rows are among the others, being what conditions kept of them.
type Sql.Table.Among (row: Type) (all: List row) (rows: List row): Prop = {
  among: ∀ (r ∈ rows) => r ∈ all
}

--| What a condition keeps.
instance Sql.Table.decAmongKept [all rows: List row] [keep: row → Bool]
    [auto before: Sql.Table.Among row all rows]:
    Decidable (Sql.Table.Among row all (rows.filter keep)) :=
  {
    holds = True,
    sound = yes => { among = r found => before.among r (List.memFilterElim _ _ found).left },
    complete = given => byComputing
  }

--| All of them.
instance Sql.Table.decAmongAll [all: List row]: Decidable (Sql.Table.Among row all all) :=
  { holds = True, sound = yes => { among = r found => found }, complete = given => byComputing }

--| **That a read of a table finds at most one row**, whichever rows the table
--| has, as long as it is [`Sql.Table.Keyed`]. `rows` is what the read means,
--| `query.rows state`. It is so when the query's `.whereIs` conditions name
--|
--| - the table's key: `Jobs.table.all |> .whereIs .id id`,
--| - a column that is `.withUnique`,
--| - or all the columns of a `.withUniqueAll`, in any order.
--|
--| Other conditions may be there as well. Nobody writes this fact: the laws that
--| need it, [`Sql.Table.readAgain`] and [`Sql.Table.firstByKey`], look for it by
--| computing, for a table and a query written out. Where the key is known by a
--| proof only, [`Sql.Table.findsOneByKey`] gives it.
--|
--| A unique column may hold a null in many rows. That makes no difference
--| here: `.whereIs .email None` finds none of them, as `=` does in SQL.
--| `.where .email Sql.isNull` finds them, and isn't a read of this kind.
type Sql.Table.FindsOne (db: Type) (row: Type) (table: Sql.Table db row) (state: db) (rows: List row): Prop = {
  reads: Sql.Table.Among row (table.rows state) rows,
  key: Sql.Table.KeyAlike row rows table.uniques
}

--| Found by its parts.
instance Sql.Table.decFindsOne [table: Sql.Table db row] [state: db] [rows: List row]
    [auto reads: Sql.Table.Among row (table.rows state) rows]
    [auto key: Sql.Table.KeyAlike row rows table.uniques]:
    Decidable (Sql.Table.FindsOne db row table state rows) :=
  { holds = True, sound = yes => { reads, key }, complete = given => byComputing }

--| That a read means the same rows after a write as before it: by computing where
--| the write was of another table, or by an equation in scope that says so of the
--| whole table, `same: after.bookings = before.bookings`. Found, as
--| [`Sql.Table.FindsOne`] is.
type Sql.Table.SameRows (row: Type) (after: List row) (before: List row): Prop = {
  is: after = before
}

--| By an equation in scope.
instance Sql.Table.decSameByFact [after before: List row]
    [auto same: after = before]:
    Decidable (Sql.Table.SameRows row after before) :=
  { holds = True, sound = yes => { is = same }, complete = given => byComputing }

--| What a condition keeps of the same rows.
instance Sql.Table.decSameKept [after before: List row] [keep: row → Bool]
    [auto same: Sql.Table.SameRows row after before]:
    Decidable (Sql.Table.SameRows row (after.filter keep) (before.filter keep)) :=
  { holds = True, sound = yes => { is = rewrite same.is }, complete = given => byComputing }

--| By computing.
instance Sql.Table.decSameRows [rows: List row]: Decidable (Sql.Table.SameRows row rows rows) :=
  { holds = True, sound = yes => { is = byComputing }, complete = given => byComputing }

--| A read by the table's key finds at most one row: [`Sql.Table.FindsOne`] for a
--| table that isn't written out, `isKey` saying what its key is.
theorem Sql.Table.findsOneByKey ∀ [auto stored: Sql.Stored k] [auto eq: DecEq k] [state: db] (table: Sql.Table db row)
    (of: FieldOf row k) (x: k)
    (isKey: table.key = Sql.unique of):
    Sql.Table.FindsOne db row table state ((table.all.whereIs of x).rows state) :=
  let all: Sql.Table.AllAlike row ((table.all.whereIs of x).rows state) table.key.fields := rewrite isKey then auto
  { reads = auto, key = { one = Witness table.key (Both (Inl byComputing) all) } }

--| Any two rows that such a read finds are one row.
theorem Sql.Table.foundOne ∀ [table: Sql.Table db row] [state: db] [rows: List row] (keyed: table.Keyed state)
    (finds: Sql.Table.FindsOne db row table state rows):
    ∀ (a b ∈ rows) => a = b :=
  a inA b inB =>
    let (unique, listed, all) := finds.key.one
    let (present, same) := all.alike a inA b inB
    unique.sameRow
      (table.rows state)
      (Sql.Table.keyedOn keyed unique listed)
      a
      b
      (finds.reads.among a inA)
      (finds.reads.among b inB)
      (unique.clashOfSame a b present same)
