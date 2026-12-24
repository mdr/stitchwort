-- expect-error: E-ABSTRACT
-- A stamp can't be taken apart to learn how one is made.
namespace FieldValueForgedMatch

import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

def honest: FieldOf Parcel Text := .owner

def inside: Nat := match honest.genuine with
  | FieldOf.Genuine.Checked => 0
