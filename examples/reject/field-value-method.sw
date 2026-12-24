-- expect-error: E-NOT-A-FIELD
namespace FieldValueMethod

import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

def Parcel.label (parcel: Parcel): Text := parcel.owner ++ " from " ++ parcel.sender

def label: FieldOf Parcel Text := .label
