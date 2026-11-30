-- expect-error: E-PARSE
-- After a `new` type's base, `with` takes only `literals`.
import Std (Nat)

type Seconds = new Nat with numbers
