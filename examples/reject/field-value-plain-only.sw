-- expect-error: E-AUTO-FALSE
namespace FieldValuePlainOnly

import Std (FieldOf, auto)

type Weight = { grams: Nat }

type Parcel = { owner: Text, weight: Weight }

-- A library that takes only a record's own field says so with a condition.
def column (field: FieldOf r a) [auto plain: field.steps.length = 1]: Text := field.at

def grams: Text := column (.weight.grams: FieldOf Parcel Nat)
