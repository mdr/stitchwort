-- expect-error: E-RECORD-UPDATE
-- Nor through a field value of the field's own steps.
namespace FieldValueForgedSteps

import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

def honest: FieldOf Parcel Text := .owner

def stepsOf: FieldOf (FieldOf Parcel Text) (List FieldOf.Step) := .steps
