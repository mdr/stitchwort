--| Statements today, for checked-text.md: the SQL is a `Text` with `?` where
--| a value goes, and the values follow as a list. The text has to pass a
--| check the compiler computes, which only a text it can see whole passes,
--| so a text built from a request's data doesn't get through by accident.
namespace Today.Sql

import Std (List, Nat, Option, Text)
import Today.SqlText (fine, places)

--| A parameter as the server's text for it.
type Value = | Null | Written (text: Text)

interface Column (a: Type) = { write: a → Value }

instance textColumn: Column Text := { write = text => Written text }

instance natColumn: Column Nat := { write = n => Written "${n}" }

--| A value as a parameter.
def param [auto column: Column a] (x: a): Value := column.write x

--| SQL text with `$1`, `$2`, … and the values that travel beside it.
abstract type Statement = { sql: Text, values: List Value }

def number: (pieces: List Text) → (next: Nat) → Text
  | [], _ => ""
  | [last], _ => last
  | [piece, ..later], next => piece ++ "$${next}" ++ number later (next + 1)

--| A statement from its text and its values, one for each `?`.
def Statement.of (sql: Text) (values: List Value)
    [auto fine: fine sql = True]
    [auto filled: places sql = values.length]:
    Statement :=
  { sql = number (sql.split '?').toList 1, values }

def Statement.text (statement: Statement): Text := statement.sql

def Statement.parameters (statement: Statement): List Value := statement.values
