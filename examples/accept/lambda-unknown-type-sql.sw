-- `Sql.Choice.of` and `Sql.Shape.of` take the function that makes a row
-- from its columns' values before the `.with`s that name the columns, so
-- nothing says what the function takes when it is reached (SW-7992). Its
-- parameters' types needn't be written: the columns piped after it give
-- them. Each query is given both ways: the two have the same term.

import Std (List, Nat, Option, Sql)

type Link = { below: Nat, above: Nat }

def linksWritten: Sql.Rows (List (Nat, Option Nat)) Link :=
  Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
    |> .select
      (Sql.Choice.of ((below above: Nat) => { below, above })
        |> .with Sql.Example.a.ofLeft
        |> .with Sql.Example.a.ofRight)

def links: Sql.Rows (List (Nat, Option Nat)) Link :=
  Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
    |> .select
      (Sql.Choice.of (below above => { below, above }) |> .with Sql.Example.a.ofLeft |> .with Sql.Example.a.ofRight)

test "chosen columns, their types from the columns" :=
  links.run Sql.Example.rows == [{ below = 2, above = 1 }, { below = 3, above = 1 }]

test "as with the types written" := links.run Sql.Example.rows == linksWritten.run Sql.Example.rows

def shapeWritten: Sql.Shape (Nat, Option Nat) (Nat, Option Nat) :=
  Sql.Shape.of ((a: Nat) (b: Option Nat) => (a, b)) |> .with Sql.Example.a |> .with Sql.Example.b

def shape: Sql.Shape (Nat, Option Nat) (Nat, Option Nat) :=
  Sql.Shape.of (a b => (a, b)) |> .with Sql.Example.a |> .with Sql.Example.b

test "a table's shape" := shape.again (4, None) == (4, None) ∧ shape.fields.length == 2
