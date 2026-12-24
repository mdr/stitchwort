-- A proof given for an automatic argument whose proposition reads a field of
-- a record written out (`(.id).get r`), inside a literal whose type is known
-- only after it: the theorem the proof is lifted to has a type the kernel
-- can check.
namespace AutoProofAboutLiteralField

import Std (FieldOf, Nat, Text, byComputing)

type Job = { id: Nat, owner: Text }

type Shape (row: Type) (f: Type) = { again: row → f }

def Shape.of (make: f): Shape row f := { again = r => make }

def Shape.with (shape: Shape row (a → f)) (field: FieldOf row a): Shape row f :=
  { again = r => shape.again r (field.get r) }

def table (shape: Shape row row) [auto whole: ∀ (r: row) => shape.again r = r]: Shape row row := shape

def given: Shape Job Job :=
  table (Shape.of (id owner => { id, owner }) |> .with (.id) |> .with (.owner)) [whole := job => byComputing]

test "the row again" := given.again { id = 7, owner = "ada" } == { id = 7, owner = "ada" }
