-- `Schema` is then only what is named `Schema.` inside the namespace, and
-- the note says how to write another of its names.
namespace Desk

import Desk.Schema (Schema)

test "two" := Schema.plain == 2
