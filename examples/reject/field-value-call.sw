-- expect-error: E-NOT-A-FIELD
namespace FieldValueCall

import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

def shout: FieldOf Parcel Text := .owner.append "!"
