-- expect-error: E-AUTO-FALSE
-- Pairs with reject/auto-false-texts.sw: the same check stated as a
-- theorem, whose error also says the statement is false and shows its
-- sides (SW-8037). The list of texts is shown one text to a line there,
-- and once: the note of what the side computes to is left out.
namespace Probe
import Std (Bool, List, Nat, Text, byDecision)

type Column = { name: Text, kind: Text, nullable: Bool }

def Column.faults (wanted: Column) (columns: List Column): List Text :=
  match columns.find (.name == wanted.name) with
    | None => ["the schema has no column ${wanted.name}: was it renamed, or is a migration not yet written?"]
    | Some column =>
      (if column.kind == wanted.kind then []
      else
        ["the column ${wanted.name} is ${column.kind} in the schema and ${wanted.kind} in the table's description"])
        ++ (if column.nullable == wanted.nullable then []
        else ["the column ${wanted.name} may be null in one of the schema and the description and not in the other"])

def faults (wanted columns: List Column): List Text := wanted.flatMap (.faults columns)

def schema: List Column := [
  { name = "id", kind = "integer", nullable = False },
  { name = "sender", kind = "text", nullable = False },
  { name = "grams", kind = "text", nullable = True }
]

def described: List Column := [
  { name = "id", kind = "integer", nullable = False },
  { name = "owner", kind = "text", nullable = False },
  { name = "grams", kind = "integer", nullable = False }
]

theorem parcelsFit: faults described schema = [] := byDecision
