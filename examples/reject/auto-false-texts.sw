-- expect-error: E-AUTO-FALSE
-- A check that lists what is wrong in words fails with its list as the
-- only account of why (SW-7997): a list of texts too long for the note's
-- line is shown one text to a line, each in full.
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

type Fitting = { wanted: List Column, fits: faults wanted schema = [] }

def parcels: Fitting := { wanted = described, fits = byDecision }
