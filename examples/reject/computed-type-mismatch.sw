-- expect-error: E-TYPE-MISMATCH
-- A type computed from values is shown as written, which names the column,
-- with what it computes to, which says why it doesn't fit (SW-7962).
import Std (List, Option)

type Column = { name: Text, nullable: Bool }

def schema: List Column := [{ name = "grams", nullable = False }, { name = "courier", nullable = True }]

def Pick (which: Bool) (yes no: Type): Type := match which with
  | True => yes
  | False => no

def CellAt (name: Text): List Column → Type
  | [] => ()
  | [column, ..rest] => Pick (column.name == name) (Pick column.nullable (Option Nat) Nat) (CellAt name rest)

def courierOf (cell: CellAt "courier" schema): Nat := cell

def gramsOf (cells: List (CellAt "courier" schema)): List Text := cells
