-- expect-error: E-AUTO-FALSE
-- A check that stops at the first rule broken, written with `Throw`
-- (SW-7725): the note says what it threw. A test's address starts with `/`.
namespace Probe
import Std (Http)

def health: Http.Request := Http.Test.get "health"
