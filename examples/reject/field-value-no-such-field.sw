-- expect-error: E-NOT-A-FIELD
namespace FieldValueNoSuchField

import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

def owner: FieldOf Parcel Text := .ownr
