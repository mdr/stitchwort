-- expect-error: E-TYPE-MISMATCH
-- Another field's stamp doesn't fit: a stamp's type says which steps, getter and setter it is for.
namespace FieldValueForgedStamp

import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

def honest: FieldOf Parcel Text := .owner

def forged: FieldOf Parcel Text := {
  steps = [{ place = 1, name = "sender" }],
  get = .owner,
  put = record x => { record | owner = x },
  putGet = record x => byComputing,
  getPut = record => byComputing,
  putPut = record x y => byComputing,
  genuine = honest.genuine
}
