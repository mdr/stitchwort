-- expect-error: E-AUTO-FALSE
-- A field given as a value is shown as the section that wrote it,
-- `(.weight.grams)`, in what couldn't be proved, not as its record of a
-- getter, a setter and their proofs (SW-8082).
import Std (FieldOf, Nat, Text)

type Weight = { grams: Nat }
type Parcel = { owner: Text, weight: Weight }

def named (field: FieldOf Parcel Nat) (name: Text) [auto same: field.at = name]: Text := name

def wrong: Text := named (.weight.grams) "grams"

def unknown (name: Text): Text := named (.weight.grams) name
