import Sql.CheckText.Operand (Column, Number, Phrase)
import Sql.CheckText.Rule (Compares, OneOf, Together)
import Sql.Kind (TextKind, IntegerKind, InstantKind, DateKind)

-- The line of a program that declares a check found in a database: what
-- the schema file suggests beside the check's own text.

--| Every word that can't name a field, since the language uses it.
def Sql.CheckText.reserved: List Text := ["ability", "algebra", "arithmetic", "byFacts", "byWalking", "calc", "cases",
  "decreasing", "def", "else", "exists", "export", "for", "forall", "handle", "if", "import", "in", "include",
  "instance", "interface", "let", "match", "namespace", "opaque", "return", "rewrite", "test", "then", "theorem",
  "type", "unfolding", "where", "with"]

--| The fields that a column's name is the way to, `load.grams` being the
--| field `grams` of the field `load`, or nothing if it can't be one.
def Sql.CheckText.fields (column: Text): Option (List Text) :=
  let fields := (column.split '.').toList
  let isField := (field: Text) =>
    match field.toList with
      | [first, ..rest] =>
        first.isAsciiLowercase
          && rest.all (char => char.isAsciiAlphanumeric || char == '_')
          && field ∉ Sql.CheckText.reserved
      | [] => False
  if fields.all isField then Some fields else None

--| A comparison as code about a `row`, with what stands round it for a column
--| that may be null: `row.ends.all (ends => row.starts < ends)`. SQL lets a
--| row through whose comparison is unknown, and so does this.
type Sql.CheckText.Side = {
  code: Text,
  kind: Sql.Kind,
  column: Option Text := None,
  unwraps: Option (Text, Text) := None
}

--| A side of a comparison in a table with these columns, or nothing if the
--| row has no such field, or the column is compared as another type than its
--| own.
def Sql.CheckText.Operand.side (operand: Sql.CheckText.Operand) (columns: List Sql.Schema.Column):
    Option Sql.CheckText.Side :=
  match operand with
    | Number value => Some { code = "${value}", kind = IntegerKind }
    | Phrase text => Some { code = Show.quoteText text, kind = TextKind }
    | Column name asText =>
      let column <- columns.find (.name == name)
      let fields <- Sql.CheckText.fields name
      let last <- fields.last
      let place := "row.${name}"
      if asText && column.kind != TextKind then None
      else if !column.nullable then Some { code = place, kind = column.kind, column = Some name }
      else if last == "row" then None
      else Some { code = last, kind = column.kind, column = Some name, unwraps = Some (place, last) }

--| The sign as the language writes it, where it compares two values of the
--| kind as the database does. Texts are only the same or not: their order
--| is the database's own, by its collation.
def Sql.CheckText.signFor (kind: Sql.Kind): (sign: Text) → Option Text
  | "=" => Some "=="
  | "<>" => Some "!="
  | sign =>
    if kind ∉ [IntegerKind, InstantKind, DateKind] then None
    else
      match sign with
        | "<=" => Some "≤"
        | ">=" => Some "≥"
        | _ => Some sign

--| The rule as code about a `row` of a table with these columns, or nothing
--| where that might not mean the same as the check, or not compile.
def Sql.CheckText.Rule.code (rule: Sql.CheckText.Rule) (columns: List Sql.Schema.Column): Option Text := match rule with
  | OneOf _ _ => None
  | Together first rest =>
    let one <- first.code columns
    let others <- rest.code columns
    Some "${one} && ${others}"
  | Compares one compared other =>
    let left <- one.side columns
    let right <- other.side columns
    let sign <- Sql.CheckText.signFor left.kind compared
    let named := (side: Sql.CheckText.Side) => side.unwraps.map .snd
    if left.kind != right.kind || left.column == right.column || (named left).isSome && named left == named right then
      None
    else
      let within := (side: Sql.CheckText.Side) (code: Text) =>
        match side.unwraps with
          | Some (place, name) => "${place}.all (${name} => ${code})"
          | None => code
      Some (within left (within right "${left.code} ${sign} ${right.code}"))

--| The rule as a function of a row. One that only asks one column that may be
--| null is written `(.n.all (n => n > 0))`, as the hint `L-METHOD-SECTION` has
--| it, and any other `(row => row.m > 0)`.
def Sql.CheckText.Rule.function (rule: Sql.CheckText.Rule) (columns: List Sql.Schema.Column): Option Text :=
  let code <- rule.code columns
  let asked := match rule with
    | Compares one _ other => [one, other].filterMap (.side columns) |> .filter .column.isSome
    | _ => []
  match asked with
    | [{ unwraps = Some _, .. }] => Some "(${code.drop "row".length})"
    | _ => Some "(row => ${code})"

--| Whether the rule reads the column.
def Sql.CheckText.Rule.names (rule: Sql.CheckText.Rule) (column: Text): Bool := match rule with
  | OneOf one _ => one == column
  | Together first rest => first.names column || rest.names column
  | Compares one _ other => [one, other].any (matches
    | Column name _ if name == column)

--| What a program can say of a check of the table's, for its author to
--| copy: the line that declares it under its own name with
--| [`Sql.Table.withCheck`], or, for a check that lists words, that the
--| column's type can have a [`Spelling`] of them. Nothing for a check that
--| isn't read, or where the line might not mean the same.
--|
--| The line fits a row whose fields are of the plain types (`Nat` or `Int`,
--| `Text`, `Instant`, `Date`), an `Option` where the column may be null.
def Sql.Schema.Table.suggestion (table: Sql.Schema.Table) (name check: Text): Option Text :=
  let rule <- Sql.CheckText.read check
  match rule.listed with
    | Some (column, words) =>
      if table.columns.any (one => one.name == column && one.kind == TextKind) then
        Some "${table.name}.${column}: a type with a `Spelling` of ${Spelling.listed words}"
      else None
    | None =>
      let function <- rule.function table.columns
      let numbered := table.columns.any (column => column.made && rule.names column.name)
      let word := if numbered then " (readsNumber := True)" else ""
      Some "${table.name}: |> .withCheck ${Show.quoteText name} ${function}${word}"
