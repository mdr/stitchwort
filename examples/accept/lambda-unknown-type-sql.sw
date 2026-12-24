-- `Sql.Choice.of` and `Sql.Shape.of` take the function that makes a row
-- from its columns' values before the `.with`s that name the columns, so
-- nothing says what the function takes when it is reached (SW-7992). Its
-- parameters' types needn't be written: the columns piped after it give
-- them. Each query is given both ways: the two have the same term.

import Std (List, Nat, Option, Sql)

type Link = { below: Nat, above: Nat }

def linksWritten: Sql.Rows (List Sql.Example.Pair) Link :=
  Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
    |> .select
      (Sql.Choice.of ((below above: Nat) => { below, above }) |> .with (Sql.ofLeft (.a)) |> .with (Sql.ofRight (.a)))

def links: Sql.Rows (List Sql.Example.Pair) Link :=
  Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
    |> .select (Sql.Choice.of (below above => { below, above }) |> .with (Sql.ofLeft (.a)) |> .with (Sql.ofRight (.a)))

test "chosen columns, their types from the columns" :=
  links.run Sql.Example.rows == [{ below = 2, above = 1 }, { below = 3, above = 1 }]

test "as with the types written" := links.run Sql.Example.rows == linksWritten.run Sql.Example.rows

def shapeWritten: Sql.Shape Sql.Example.Pair Sql.Example.Pair :=
  Sql.Shape.of ((a: Nat) (b: Option Nat) => { a, b }) |> .with (.a) |> .with (.b)

def shape: Sql.Shape Sql.Example.Pair Sql.Example.Pair := Sql.Shape.of (a b => { a, b }) |> .with (.a) |> .with (.b)

test "a table's shape" := shape.again { a = 4, b = None } == { a = 4, b = None } ∧ shape.fields.length == 2
