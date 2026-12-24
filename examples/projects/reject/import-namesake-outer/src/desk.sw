-- `Schema` is then the namespace, which has no `current`: the note says to
-- import from inside it instead.
namespace Desk

import Desk (Schema)

test "one" := Schema.current == 1
