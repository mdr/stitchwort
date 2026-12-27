-- expect-error: E-ATTRIBUTE
-- `@[audit.given]` says that something outside treats a type as the instance
-- the compiler finds for it says, so `stitchwort audit` lists a call given
-- another. Only the standard library uses it.

import Std (Text)

@[audit.given]
interface Spoken (a: Type) = { say: a → Text }
