-- expect-error: E-MARK-NAME-CLASH
-- Two fields can't have one key.
import Std (Text)

@[json]
type Parcel = { postcode: Text, @[json.name "postcode"] town: Text }
