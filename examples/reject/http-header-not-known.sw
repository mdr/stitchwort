-- expect-error: E-AUTO-STUCK
-- The value of a response's header isn't known as the program is compiled: the
-- library says how to add one that is made while the program runs.

import Std (Http, Text)
import Std.Http (Response)

def tagged (tag: Text): Response := (Http.okText "text/plain" "hello").withHeader "x-tag" tag
