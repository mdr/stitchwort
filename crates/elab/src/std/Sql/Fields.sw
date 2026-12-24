--| A table's columns written as the row's fields. Where the library takes
--| a column, a program writes the field, `.owner`, and declares nothing:
--| the column's name in the database is the field's, and it is read and
--| replaced as the field is ([`FieldOf`]).
--|
--| ```
--| Sql.unique (.id)                           -- a key
--| Sql.to (.delivered) True                   -- a change
--| (Sql.is owner).on (.owner)                 -- a condition
--| Sql.ofLeft (.due)                          -- a column of a join's left side
--| ```
--|
--| A condition is a test of one value put on a field. The test knows
--| nothing of rows (`Sql.is x`, `Sql.atLeast x`, `Sql.isNull`), and
--| [`Sql.Test.on`] is the one place a test and a field become a
--| [`Sql.Condition`].

--| The column a field is: named as the field, read and replaced as it is.
--| A field of a field (`.weight.grams`) has both names, joined with a
--| dot: no table has such a column, so a database refuses a statement
--| that names it.
def Sql.column (of: FieldOf row a): Sql.Column row a :=
  { name = Text.joinWith (of.steps.map .name) ".", get = of.get, put = of.put }

--| The field as a column with its value's type forgotten: for a
--| [`Sql.Link`], and to join on.
def Sql.field [auto stored: Sql.Stored a] (of: FieldOf row a): Sql.Field row := (Sql.column of).field

--| The field as a key or a unique constraint by itself.
def Sql.unique [auto stored: Sql.Stored a] (of: FieldOf row a): Sql.Unique row := (Sql.column of).unique

--| The change that sets the field's column to `x`.
def Sql.to [auto stored: Sql.Stored a] (of: FieldOf row a) (x: a): Sql.Change row := (Sql.column of).to x

--| A test of one value, to put on a column: what the column is compared
--| with, not which column. `at` is the test of a column called `name`
--| whose rows are the values themselves.
type Sql.Test (a: Type) = { at: (name: Text) → Sql.Condition a }

--| A column of a table whose rows are single values: what a test is
--| written about.
def Sql.Test.itself (name: Text): Sql.Column a a := { name, get = x => x, put = old new => new }

--| The test put on a field: the condition that the field's column passes
--| it. Every condition on a field is made here.
def Sql.Test.on (test: Sql.Test a) (of: FieldOf row a): Sql.Condition row :=
  let condition := test.at (Sql.column of).name
  { pieces = condition.pieces, truth = condition.truth ∘ of.get }

--| Equal to `x`. Unknown when either is null: see [`Sql.Column.is`].
def Sql.is [auto stored: Sql.Stored a] [auto eq: DecEq a] (x: a): Sql.Test a :=
  { at = name => (Sql.Test.itself name).is x }

--| Null.
def Sql.isNull: Sql.Test (Option a) := { at = name => (Sql.Test.itself name).isNull }

--| Not null.
def Sql.notNull: Sql.Test (Option a) := { at = name => (Sql.Test.itself name).notNull }

--| `x` or more: see [`Sql.Column.atLeast`].
def Sql.atLeast [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (x: a): Sql.Test a :=
  { at = name => (Sql.Test.itself name).atLeast x }

--| `x` or less: see [`Sql.Column.atMost`].
def Sql.atMost [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (x: a): Sql.Test a :=
  { at = name => (Sql.Test.itself name).atMost x }

--| The opposite test. Unknown stays unknown: see [`Sql.Condition.not`].
def Sql.Test.not (test: Sql.Test a): Sql.Test a := { at = name => (test.at name).not }

--| A test on a field is the condition the library has always made for
--| the field's column, so every law about that condition is a law about
--| this one.
theorem Sql.Test.onIs ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] (of: FieldOf row a) (x: a):
    (Sql.is x).on of = (Sql.column of).is x :=
  byComputing

theorem Sql.Test.onIsNull ∀ (of: FieldOf row (Option a)): Sql.isNull.on of = (Sql.column of).isNull := byComputing

theorem Sql.Test.onAtLeast ∀ [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (of: FieldOf row a) (x: a):
    (Sql.atLeast x).on of = (Sql.column of).atLeast x :=
  byComputing

theorem Sql.Test.onNot ∀ (test: Sql.Test a) (of: FieldOf row a): test.not.on of = (test.on of).not := byComputing

--| The rows with the field equal to `x`.
def Sql.Query.whereIs [auto stored: Sql.Stored a] [auto eq: DecEq a] (query: Sql.Query db row) (of: FieldOf row a)
    (x: a):
    Sql.Query db row :=
  query.where ((Sql.is x).on of)

--| A field of a join's left side.
def Sql.ofLeft (of: FieldOf row a): Sql.Expr (Sql.Joined row other) a := (Sql.column of).ofLeft

--| A field of a join's right side.
def Sql.ofRight (of: FieldOf row a): Sql.Expr (Sql.Joined other row) a := (Sql.column of).ofRight

--| A field of a left join's right side: `None` where no right row went
--| with the left one. For a field that may itself be null,
--| [`Sql.ifAnyValue`].
def Sql.ifAny (of: FieldOf row a): Sql.Expr (Sql.Joined other (Option row)) (Option a) := (Sql.column of).ifAny

--| A field of a left join's right side that may itself be null.
def Sql.ifAnyValue (of: FieldOf row (Option a)): Sql.Expr (Sql.Joined other (Option row)) (Option a) :=
  (Sql.column of).ifAnyValue

--| The field's column, smallest first, nulls last.
def Sql.ascending [auto ranked: Sql.Ranked a] (of: FieldOf row a): Sql.Order row := (Sql.column of).ascending

--| The field's column, greatest first, nulls first.
def Sql.descending [auto ranked: Sql.Ranked a] (of: FieldOf row a): Sql.Order row := (Sql.column of).descending

type Sql.Fields.Parcel = { id: Nat, owner: Text, courier: Option Nat }

test "a field's column has the field's name, and a test on it is the column's condition" :=
  let parcel: Sql.Fields.Parcel := { id = 1, owner = "ada", courier = None }
  (Sql.column (.owner): Sql.Column Sql.Fields.Parcel Text).name == "owner"
    ∧ ((Sql.is "ada").on (.owner)).holds parcel
    ∧ !(((Sql.is "ada").not.on (.owner)).holds parcel)
    ∧ (Sql.isNull.on (.courier)).holds parcel
    ∧ ((Sql.to (.owner) "eve": Sql.Change Sql.Fields.Parcel).apply parcel).owner == "eve"
    ∧ (Sql.unique (.id): Sql.Unique Sql.Fields.Parcel).fields.map .name == ["id"]
