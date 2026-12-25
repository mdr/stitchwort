-- expect-error: E-ATTRIBUTE
-- `@[audit.byWord]` says that values of a type pair a text with a meaning by
-- their author's word, which `stitchwort audit` then lists. Only the standard
-- library uses it.

import Std (Text)

@[audit.byWord]
type Remark = { text: Text, means: Text → Text }
