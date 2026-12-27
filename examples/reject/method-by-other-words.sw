-- expect-error: E-UNKNOWN-FIELD
-- `orFailWith` is no misspelling of `callOrFail`, but shares two words with it.
import Std (Fail, Nat)
import Std.Http (Client, Endpoint, Origin)

def asked (endpoint: Endpoint Nat Nat) (origin: Origin): {Client, Fail} Nat := endpoint.orFailWith origin 1
