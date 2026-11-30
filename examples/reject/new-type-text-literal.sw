-- expect-error: E-TYPE-MISMATCH
-- A text literal isn't a `new` type over `Text` either, unless it was
-- declared `with literals` (D3829).
import Std (Text)

type UserId = new Text

def admin: UserId := "root"
