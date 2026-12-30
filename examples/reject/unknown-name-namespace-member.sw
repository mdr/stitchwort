-- expect-error: E-UNKNOWN-FIELD
-- A namespace that exists (`Float.Theory`) but has no such member names the
-- member, not the namespace segment, and suggests near members of the
-- namespace. Each line is one error.
import Std (Float, Nat)

def a (x: Float): Int := Float.Theory.unitz x
def b (x: Float): Bool := Float.Theory.orCase x
