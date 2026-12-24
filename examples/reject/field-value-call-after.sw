-- expect-error: E-TYPE-MISMATCH
-- `.owner.is "x"` is a function of a parcel, so `.owner` isn't the field
-- there: the field stands alone and the test is written beside it.
namespace FieldValueCallAfter

import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

type Condition (r: Type) = { words: Text }

def is (field: FieldOf r a) (x: a): Condition r := { words = field.at }

def owned: Condition Parcel := .owner.is "ada"
