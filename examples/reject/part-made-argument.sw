-- expect-error: E-NOT-A-FIELD
--| A value made one step at a time, given to a call before it is done:
--| the error is at that value, whatever library it is from, and names no
--| step where the type's namespace has none.
namespace PartMadeArgument

import Std (FieldOf, Nat, Text)

type Parcel = { owner: Text, grams: Nat }

type Reader (row: Type) = { read: Text → row }

def sorted (reader: Reader row) (by: FieldOf row Nat): Text → Nat := text => by.get (reader.read text)

def half: Reader (Nat → Parcel) := { read = owner grams => { owner, grams } }

def byWeight: Text → Nat := sorted half (.grams)
