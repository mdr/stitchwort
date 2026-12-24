-- With no import, the note gives the one that brings `Schema.current`:
-- `import Desk (Schema)` would not.
namespace Desk

test "one" := Schema.current == 1
