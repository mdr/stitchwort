-- expect-error: E-MARK
-- An attribute that says how a marked type is written means nothing on a
-- type without the mark.
import Std (Text)

type Parcel = { @[json.name "post_code"] postcode: Text }
