-- There is a type called `Schema` in the library, and none in
-- `Desk.Schema`: the note is about the latter.
namespace Desk

import Desk.Schema (Schema.current)

test "one" := Schema.current == 1
