-- expect-error: E-CANNOT-INFER
-- Nothing says which record the field belongs to.
namespace FieldValueUnknownRecord

import Std (FieldOf)

def nameOf (field: FieldOf r a): Text := field.at

def name: Text := nameOf (.weight.grams)
