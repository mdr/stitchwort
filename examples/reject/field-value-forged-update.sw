-- expect-error: E-RECORD-UPDATE
-- A field's name can't be changed by hand: no stamp for the new name can be given.
namespace FieldValueForgedUpdate

import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

def honest: FieldOf Parcel Text := .owner

def forged: FieldOf Parcel Text := { honest | steps = [{ place = 1, name = "sender" }] }
