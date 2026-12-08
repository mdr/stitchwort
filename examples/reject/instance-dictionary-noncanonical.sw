-- expect-error: E-INSTANCE-SUPER
-- A global instance's dictionary arguments are the ones the compiler finds
-- (docs/proposals/multi-parameter-interfaces.md R4), as its superclasses
-- are, so every way of reaching an `Origin Int` agrees. This one names
-- another.

interface Origin (k: Type) = { origin: k }

instance Origin.instInt: Origin Int := { origin = 0 }

def one: Origin Int := { origin = 1 }

interface Scaling (d k: Type) [auto origin: Origin k] = { scale: k → d → d }

type Step = { size: Int }

instance Scaling.instStep: Scaling Step Int [origin := one] := { scale = p s => { size = p * s.size } }
