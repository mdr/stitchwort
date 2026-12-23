-- Experiment for postgres.md, §2: the statement type's home. Outside this
-- namespace a `Statement` can't be built from parts or looked into, and no
-- function here turns a value into SQL text. It is a namespace of its own
-- because an abstract type's home seals its definitions, and Pg.sw's
-- generated ones (a type's `==`, an ability's operations) then fail to
-- check (postgres.md, findings).
namespace Pg.Statement

import Std (List, Nat, Option, Result, Text)

-- Values: text on the wire, as Postgres writes and reads every type

--| One parameter or one column of a row, as the server's text for it.
type Value = | Null | Written (text: Text)

--| How a type is written as a parameter and read from a column.
interface Column (a: Type) = { write: a → Value, read: Value → Result a Text }

instance textColumn: Column Text := {
  write = text => Written text,
  read = match
    | Written text => Ok text
    | Null => Err "null where a text was expected"
}

instance natColumn: Column Nat := {
  write = n => Written "${n}",
  read = match
    | Written text => text.toNat.toResult "not a whole number: ${text}"
    | Null => Err "null where a number was expected"
}

--| A column that may be null is an `Option`, and only an `Option` reads one.
instance optionColumn [auto column: Column a]: Column (Option a) := {
  write = match
    | Some x => column.write x
    | None => Null,
  read = match
    | Null => Ok None
    | written => (column.read written).map Some
}

-- Rows

type Row = List Value

--| What the `row` mark gives a record: its columns' names, in field order,
--| and how a row of that many values becomes one.
interface Record (a: Type) = { columns: List Text, read: Row → Result a Text }

-- Statements

type Piece = | Fixed (sql: Text) | Hole (value: Value)

--| A statement: SQL text with numbered places, and the values for them,
--| which travel apart from the text (the protocol's Parse and Bind). Outside
--| this namespace there is no way to look inside one or build one from
--| parts, and no function here turns a value into SQL text.
abstract type Statement = { pieces: List Piece }

--| What a text literal checked against `Statement` would become: its text
--| between the `${…}`s, and each `${…}`'s value. Stands in for that literal
--| form, which doesn't exist yet: the one function here that takes SQL as a
--| `Text`, so the one a program must not be able to call with a computed
--| text (postgres.md, question 1).
def Statement.template (fixed: List Text) (values: List Value): Statement := match fixed, values with
  | [sql, ..laterSql], [value, ..laterValues] =>
    { pieces = [Fixed sql, Hole value, ..(Statement.template laterSql laterValues).pieces] }
  | onlySql, _ => { pieces = onlySql.map Fixed }

--| A value as a parameter.
def toValue [auto column: Column a] (x: a): Value := column.write x

--| Two statements' texts joined, each keeping its own values: how optional
--| filters are added.
def Statement.append (first second: Statement): Statement := { pieces = first.pieces ++ second.pieces }

def Statement.render: (pieces: List Piece) → (next: Nat) → Text
  | [], _ => ""
  | [Fixed sql, ..later], next => sql ++ Statement.render later next
  | [Hole _, ..later], next => "$${next}" ++ Statement.render later (next + 1)

--| The text sent to the server, with `$1`, `$2`, … where the values go.
def Statement.text (statement: Statement): Text := Statement.render statement.pieces 1

--| The values sent beside the text, in the order of their places.
def Statement.parameters (statement: Statement): List Value :=
  statement.pieces.filterMap (match some | Hole value => value)

--| A marked record's column names as a statement's text: `owner, postcode`.
--| They come from the type's declaration, never from a value.
def Statement.columns (a: Type) [auto record: Record a]: Statement :=
  { pieces = [Fixed (record.columns.joinWith ", ")] }
