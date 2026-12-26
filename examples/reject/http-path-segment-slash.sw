-- expect-error: E-AUTO-FALSE
-- A path's segment is one piece of an address: a slash in it would be sent as %2F.
import Std (Http)
import Std.Http (FixedPath, Path)

def items: FixedPath := Path.from "v1/items/"
