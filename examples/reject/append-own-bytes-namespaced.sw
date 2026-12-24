-- expect-error: E-TYPE-MISMATCH
-- As `append-own-bytes.sw`, under a `namespace` line: the program's own
-- `Bytes` is then `Probe.Bytes` from its module's root, and the message
-- still names the library's in full.
namespace Probe

type Bytes = { toList: List Nat }

def join (a b: Bytes): Bytes := a ++ b
