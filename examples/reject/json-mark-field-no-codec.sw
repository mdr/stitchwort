-- expect-error: E-MARK-FIELD
-- Only marked types convert: a field whose type has no codec is refused at
-- the field, with the way out.
import Std (Text)

type Depot = { name: Text }

@[json]
type Parcel = { postcode: Text, depot: Depot }
