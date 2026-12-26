-- expect-error: E-MARK
-- A style there isn't.
import Std (Text)

@[json, json.names "snake"]
type Parcel = { sentBy: Text }
