-- docs/proposals/sql-ability.md, choice 1: what the handler over a real
-- connection needs that the model doesn't: a row read back from its cells.
-- A reader is a blank row and, for each column, how its cell is put into a
-- row; and what was written reads back, proved once for a table.
--
--   $ stitchwort test reader.sw
import Std (Int, Sql)
import Std.Sql.Value (Null, Words, Whole, Flag)

type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}

def Parcels.id: Sql.Column Parcel Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Parcels.tracking: Sql.Column Parcel Text :=
  { name = "tracking", get = .tracking, put = r x => { r | tracking = x } }
def Parcels.owner: Sql.Column Parcel Text := { name = "owner", get = .owner, put = r x => { r | owner = x } }
def Parcels.grams: Sql.Column Parcel Nat := { name = "grams", get = .grams, put = r x => { r | grams = x } }
def Parcels.courier: Sql.Column Parcel (Option Nat) :=
  { name = "courier", get = .courier, put = r x => { r | courier = x } }
def Parcels.delivered: Sql.Column Parcel Bool :=
  { name = "delivered", get = .delivered, put = r x => { r | delivered = x } }

-- The library part: `Sql.Stored` would gain `read`.

def readNat: Sql.Value → Option Nat
  | Whole number => number.toNatChecked
  | _ => None
def readText: Sql.Value → Option Text := match some | Words text => text
def readBool: Sql.Value → Option Bool := match some | Flag flag => flag
def readOption (read: Sql.Value → Option a): Sql.Value → Option (Option a)
  | Null => Some None
  | value => (read value).map Some

--| One column of a reader: the cell it writes for a row, and a row with
--| the cell's value put in.
type Cell (row: Type) = {
  write: row → Sql.Value,
  read: Sql.Value → row → Option row
}

def cell [auto stored: Sql.Stored a] (column: Sql.Column row a) (read: Sql.Value → Option a): Cell row :=
  { write = r => stored.write (column.get r), read = value r => (read value).map (column.put r) }

def readInto (cells: List (Cell row)) (values: List Sql.Value) (r: row): Option row := match cells, values with
  | [], [] => Some r
  | [first, ..rest], [value, ..others] => (first.read value r).flatMap (readInto rest others)
  | _, _ => None

-- The author's part: a blank row and the cells, in the table's order.

def Parcels.blank: Parcel := { id = 0, tracking = "", owner = "", grams = 0, courier = None, delivered = False }

def Parcels.cells: List (Cell Parcel) := [
  cell Parcels.id readNat,
  cell Parcels.tracking readText,
  cell Parcels.owner readText,
  cell Parcels.grams readNat,
  cell Parcels.courier (readOption readNat),
  cell Parcels.delivered readBool
]

test "a row from its cells; a cell of the wrong kind is no row" :=
  readInto Parcels.cells [Whole 4, Words "SW4", Words "cy", Whole 5, Null, Flag True] Parcels.blank
    == Some { id = 4, tracking = "SW4", owner = "cy", grams = 5, courier = None, delivered = True }
    ∧ readInto Parcels.cells [Whole 4, Words "SW4", Words "cy", Whole (-5), Null, Flag True] Parcels.blank == None

--| What is written reads back as the same parcel.
theorem Parcels.readBack ∀ (parcel: Parcel):
    readInto Parcels.cells (Parcels.cells.map (.write parcel)) Parcels.blank = Some parcel :=
  match parcel with
    | { id, tracking, owner, grams, courier = None, delivered } => byComputing
    | { id, tracking, owner, grams, courier = Some courier, delivered } => byComputing
