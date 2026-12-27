-- expect-error: E-ATTRIBUTE-UNKNOWN
-- One error, at the attribute. The type has its fields all the same, so what
-- reads them, or compares two of its values, isn't refused as well. (SW-8749)
import Std (List, Nat, Text)

type Parcel = { @[sql.name "number"] id: Nat, name: Text }

def isBig (parcel: Parcel): Bool := parcel.id > 3

def names (parcels: List Parcel): List Text := parcels.map .name

def isSame (parcel other: Parcel): Bool := parcel == other
