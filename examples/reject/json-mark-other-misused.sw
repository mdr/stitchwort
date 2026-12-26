-- expect-error: E-MARK
-- `json.other` is for one constructor, with one field, and no name.
import Std (SafeNat, Text)

@[json]
type Bare = | Paid | @[json.other] Other

@[json]
type Wide = | Paid | @[json.other] Other (word: Text) (count: SafeNat)

@[json]
type Twice =
  | Paid
  | @[json.other] Other (word: Text)
  | @[json.other] Rest (word: Text)

@[json]
type Named = | Paid | @[json.other, json.name "rest"] Other (word: Text)
