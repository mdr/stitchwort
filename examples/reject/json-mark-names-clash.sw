-- expect-error: E-MARK-NAME-CLASH
-- Two names that come out the same in the type's style.
import Std (Text)

@[json, json.names "snake_case"]
type Parcel = { sentBy: Text, sent_by: Text }

@[json, json.names "snake_case"]
type Charge = { chargeId: Text, @[json.name "charge_id"] payer: Text }
