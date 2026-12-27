-- The sum and the difference of two numbers of a row, worked out by the
-- database, with what they mean on the model and their laws.

--| A type that can be added to and taken from in a query, and `c`, the type
--| of the result: whole numbers (`Nat`, `Int`, `SafeNat`, `SafeInt`) give an
--| `Int`, since a difference of two `Nat` columns can be below nothing, and an
--| `Option` of one gives an `Option Int`, a null making the result null.
--| `amount` is the number, and `both` works on two of them. Moments, days
--| and texts have no instance.
--|
--| An instance for a type of your own is [`Sql.Addend.of`], and must give the
--| number as it is written in the column, which nothing checks.
@[audit.byWord]
interface Sql.Addend (a: Type) (c: Type) = {
  amount: a → c,
  both: (Int → Int → Int) → c → c → c
}

--| A type of your own that is held as a whole number, `amount` being that
--| number:
--|
--|   import Std (Int, Nat, Sql)
--|
--|   type Pence = new Nat
--|   instance Pence.addend: Sql.Addend Pence Int := Sql.Addend.of (.value.toInt)
--|
--| Nothing checks that it is that number, so `stitchwort audit` names the
--| instance under the theorems that rest on it.
@[audit.byWord]
def Sql.Addend.of (amount: a → Int): Sql.Addend a Int := { amount, both = work => work }

instance Sql.Addend.nat: Sql.Addend Nat Int := Sql.Addend.of .toInt

instance Sql.Addend.int: Sql.Addend Int Int := Sql.Addend.of (n => n)

instance Sql.Addend.safeNat: Sql.Addend SafeNat Int := Sql.Addend.of .value.toInt

instance Sql.Addend.safeInt: Sql.Addend SafeInt Int := Sql.Addend.of .value

instance Sql.Addend.option [auto addend: Sql.Addend a Int]: Sql.Addend (Option a) (Option Int) :=
  { amount = .map addend.amount, both = work first second => first.flatMap (second.map ∘ work) }

--| Two values put together by `sign` in SQL and by `work` on the model. Each
--| is cast to `bigint` first: PostgreSQL adds two `integer` columns as such,
--| and answers with an error past 2^31 - 1.
def Sql.Expr.workedWith [auto left: Sql.Addend a c] [auto right: Sql.Addend b c] (expr: Sql.Expr row a)
    (other: Sql.Expr row b) (name sign: Text) (work: Int → Int → Int):
    Sql.Expr row c :=
  {
    said = naming => "(cast(${expr.said naming} as bigint) ${sign} cast(${other.said naming} as bigint))",
    column = {
      name,
      get = r => left.both work (left.amount (expr.column.get r)) (right.amount (other.column.get r)),
      put = r _ => r
    },
    worked = True
  }

--| This value and the other added up, in each row:
--| `(Sql.the .net).plus (Sql.the .vat)`. See [`Sql.Expr.minus`], which says
--| where it can be used, and what becomes of nulls and of large numbers.
@[
  auto.help "either both columns may be null (an `Option`) or neither: `.orZero` on the one that may be, `(Sql.the .discount).orZero`, counts a null as 0"
]
def Sql.Expr.plus [auto left: Sql.Addend a c] [auto right: Sql.Addend b c]
    (expr: Sql.Expr row a) (other: Sql.Expr row b):
    Sql.Expr row c :=
  expr.workedWith other "sum of two" "+" (x y => x + y)

--| This value less the other, in each row. What is left to pay, the most
--| first:
--|
--|     invoices.ordered ((Sql.the .total).minus (Sql.the .paid)).descending
--|
--| It is a value like any other: to order by, to choose, to group by, to
--| take a total of (`.sum`), and to ask for. Two columns are compared by
--| their difference: `.whereThat (((Sql.the .total).minus (Sql.the
--| .paid)).passes (Sql.moreThan 0))` keeps the rows where less is paid than
--| the total ([`Sql.minusMoreThanHolds`]). Of a join, name the sides:
--| `(Sql.the .left.total).minus (Sql.the .right.paid)`. Of groups,
--| `Sql.byKey.second.minus Sql.byTotal`.
--|
--| Where what is paid is no column but the sum of another table's rows,
--| [`Sql.WithTotals.of`] puts that sum beside each row, as a field.
--|
--| **Below nothing.** The result is an `Int`, also of two `Nat` columns:
--| 3 less 5 is -2, here and in the database, and not the 0 that `3 - 5` is
--| for a `Nat`.
--|
--| **Nulls.** If either column may be null, the result is an `Option Int`,
--| `None` where either is null, and both sides must be an `Option`. To count
--| a null as nothing, [`Sql.Expr.orZero`].
--|
--| **Large numbers.** The database works in `bigint`. The difference of two
--| `Nat` columns always fits ([`Sql.minusFits`]). Another result may not: a
--| sum past 2^63 - 1, say. The model has the number, and the database
--| answers the whole statement with an error, never with another number, as
--| it does for [`Sql.Expr.sum`]. It may do so for a row that another
--| condition of the query leaves out, since it chooses which to ask first.
--|
--| **A number of the program's** isn't put into the SQL: move it to the
--| other side of the comparison. "At least 5 more than" is `minus` and
--| `Sql.atLeast 5`; an order is the same with it or without; in an answer,
--| add it in the program.
--|
--| An ordinary index on a column doesn't serve these.
@[
  auto.help "either both columns may be null (an `Option`) or neither: `.orZero` on the one that may be, `(Sql.the .discount).orZero`, counts a null as 0"
]
def Sql.Expr.minus [auto left: Sql.Addend a c] [auto right: Sql.Addend b c]
    (expr: Sql.Expr row a) (other: Sql.Expr row b):
    Sql.Expr row c :=
  expr.workedWith other "difference" "-" (x y => x - y)

--| The number, or 0 where the column is null, or where a left join found no
--| row: `(Sql.the .total).minus (Sql.the .discount).orZero`. Sent as
--| `coalesce`.
def Sql.Expr.orZero [auto addend: Sql.Addend a Int] (expr: Sql.Expr row (Option a)): Sql.Expr row Int := {
  said = naming => "coalesce(cast(${expr.said naming} as bigint), 0)",
  column = { name = "or zero", get = r => ((expr.column.get r).map addend.amount).getOr 0, put = r _ => r },
  worked = True
}

--| The sum of two `Nat` columns, as a number.
theorem Sql.plusIs ∀ (of other: FieldOf row Nat) (r: row):
    ((Sql.the of).plus (Sql.the other)).column.get r = (of.get r).toInt + (other.get r).toInt :=
  byComputing

--| The difference of two `Nat` columns, as a number, which may be below 0.
theorem Sql.minusIs ∀ (of other: FieldOf row Nat) (r: row):
    ((Sql.the of).minus (Sql.the other)).column.get r = (of.get r).toInt - (other.get r).toInt :=
  byComputing

--| A row passes "the difference is more than 0" exactly when the first
--| column's number is more than the second's.
theorem Sql.minusMoreThanHolds ∀ (of other: FieldOf row Nat) (r: row):
    (((Sql.the of).minus (Sql.the other)).passes (Sql.moreThan 0)).holds r = (other.get r < of.get r) :=
  cases

--| A row passes "the difference is at least 0" exactly when the first
--| column's number is the second's or more.
theorem Sql.minusAtLeastHolds ∀ (of other: FieldOf row Nat) (r: row):
    (((Sql.the of).minus (Sql.the other)).passes (Sql.atLeast 0)).holds r = (other.get r ≤ of.get r) :=
  cases

--| A row passes "more than `x`" exactly when the number worked out from it is
--| more: for a sum or a difference of any columns, such as a total less two
--| others.
theorem Sql.passesMoreThan ∀ (expr: Sql.Expr row Int) (x: Int) (r: row):
    (expr.passes (Sql.moreThan x)).holds r = (x < expr.column.get r) :=
  cases

--| A row passes "at least `x`" exactly when the number worked out from it is
--| `x` or more.
theorem Sql.passesAtLeast ∀ (expr: Sql.Expr row Int) (x: Int) (r: row):
    (expr.passes (Sql.atLeast x)).holds r = (x ≤ expr.column.get r) :=
  cases

--| The difference of two natural numbers that a column can hold is one that
--| `bigint` holds, so the database never refuses it.
theorem Sql.minusFits ∀ (x y: Nat)
    (first: Sql.fitsBigint x.toInt = True)
    (second: Sql.fitsBigint y.toInt = True):
    Sql.fitsBigint (x.toInt - y.toInt) = True :=
  arithmetic

--| Where either value is null, so is the difference.
theorem Sql.minusNull ∀ (of other: FieldOf row (Option Nat)) (r: row)
    (none: of.get r = None ∨ other.get r = None):
    ((Sql.the of).minus (Sql.the other)).column.get r = None :=
  cases

test "Sql: a difference is below nothing where it is, and null where a column is" :=
  let all := Sql.Example.table.all
  let kept := (Sql.the Sql.Example.a).minus (Sql.the Sql.Example.b).orZero
  let known := (Sql.the Sql.Example.b).minus (Sql.the Sql.Example.b)
  let chosen :=
    (all.select (Sql.Choice.of ((kept: Int) (known: Option Int) => (kept, known)) |> .with kept |> .with known))
  chosen.run [{ a = 3, b = Some 5 }, { a = 3, b = None }] == [(-2, Some 0), (3, None)]
    ∧ chosen.statement.text
      == "select (cast(\"a\" as bigint) - cast(coalesce(cast(\"b\" as bigint), 0) as bigint)) as \"difference\", (cast(\"b\" as bigint) - cast(\"b\" as bigint)) as \"difference\" from \"pairs\""

test "Sql: two columns are compared by their difference, and a join's by its sides" :=
  let less := (Sql.the Sql.Example.a).minus (Sql.the Sql.Example.b).orZero
  let joined := Sql.Example.table.all.leftJoin Sql.Example.table.all Sql.Example.above
  let both := (Sql.the (.left.a)).plus (Sql.ifAny Sql.Example.a).orZero
  (Sql.Example.table.all.whereThat (less.passes (Sql.lessThan 0))).statement
    == {
      text = "select \"a\", \"b\" from \"pairs\" where (cast(\"a\" as bigint) - cast(coalesce(cast(\"b\" as bigint), 0) as bigint)) < $1",
      values = [Sql.Value.Whole 0]
    }
    ∧ (joined.total both.sum).statement.text.startsWith
        "select cast(sum((cast(\"l\".\"a\" as bigint) + cast(coalesce(cast(\"r\".\"a\" as bigint), 0) as bigint))) as bigint) from "
    ∧ (Sql.Example.table.all.ordered less.descending).run [{ a = 1, b = Some 9 }, { a = 2, b = None }]
      == [{ a = 2, b = None }, { a = 1, b = Some 9 }]
