-- expect-error: E-ABSTRACT
-- The stamp itself can't be written outside the library.
namespace FieldValueForgedConstructor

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
  genuine = FieldOf.Genuine.Checked
}
