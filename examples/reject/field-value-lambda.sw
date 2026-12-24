-- expect-error: E-TYPE-MISMATCH
-- A field is written as a section, not as the function that reads it.
namespace FieldValueLambda

import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

def owner: FieldOf Parcel Text := p => p.owner
