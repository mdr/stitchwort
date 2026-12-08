-- expect-error: E-INSTANCE-NONE
-- The scalar type of `Scaling.scale 2 x` isn't known when no `Scaling Bool`
-- instance is found, and the goal leaves out the dictionary of that unknown
-- scalar: `Scaling Bool _k`, not `Scaling Bool _k [ring := CommutativeRing _k]`.

import Std (CommutativeRing)

interface Scaling (d k: Type) [auto ring: CommutativeRing k] = { scale: k → d → d }

instance Scaling.instInt: Scaling Int Int := { scale = p x => p * x }

def h (x: Bool): Bool := Scaling.scale 2 x
