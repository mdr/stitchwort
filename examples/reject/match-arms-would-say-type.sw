-- expect-error: E-UNSOLVED
-- A `match` on a value whose type only its arms would settle (SW-7694), as
-- `match Json.decodeText body with | Ok request => price request` is: the
-- `match` waits for the type before it reads them. The note says so, and
-- the form that reads the arms first.
namespace Probe
import Std (Nat, Option, Text)

def read [a: Type] (text: Text): Option a := None

def size (text: Text): Nat := match read text with
  | Some n => Succ n
  | None => 0
