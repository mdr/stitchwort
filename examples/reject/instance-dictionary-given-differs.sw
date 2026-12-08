-- expect-error: E-TYPE-MISMATCH
-- A goal that names a dictionary other than the canonical one is shown
-- with it, and so is the instance's answer, so the two sides don't look
-- alike: `Scaling Int Int [origin := Origin.instInt]` against `… [origin :=
-- one]`.

interface Origin (k: Type) = { origin: k }

instance Origin.instInt: Origin Int := { origin = 0 }

def one: Origin Int := { origin = 1 }

interface Scaling (d k: Type) [auto origin: Origin k] = { scale: k → d → d }

instance Scaling.instInt: Scaling Int Int := { scale = p x => p * x }

def viaOne [auto s: Scaling Int Int [origin := one]] (x: Int): Int := Scaling.scale 2 x

def useIt: Int := viaOne 3
