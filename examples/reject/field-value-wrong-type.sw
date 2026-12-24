-- expect-error: E-TYPE-MISMATCH
namespace FieldValueWrongType

import Std (FieldOf)

type Parcel = { owner: Text, weight: Nat }

def weight: FieldOf Parcel Text := .weight
