-- expect-error: E-AUTO-FALSE
-- A `Bool` test made of several rules is false (SW-7725): notes say which
-- rule, and which character broke it. A header's name has no capitals.
namespace Probe
import Std (Http)

def cache: Http.Header := Http.Header.of "Cache-Control" "no-store"
