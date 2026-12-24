-- expect-error: E-NOT-A-FIELD
-- A later step misspelt is the same error as a first one.
namespace FieldValueNestedMisspelt

import Std (FieldOf)

type Weight = { grams: Nat }

type Parcel = { owner: Text, weight: Weight }

def grams: FieldOf Parcel Nat := .weight.gram
