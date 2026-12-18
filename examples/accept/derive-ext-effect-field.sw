-- A record with an effect computation as a field is accepted, whether or not
-- it gets a generated `T.ext` (SW-7178).
import Std (Effect)

type Holder = { inner: Effect.Comp Effect.NoOp Effect.NoRes Nat }

def holderInner (holder: Holder): Effect.Comp Effect.NoOp Effect.NoRes Nat := holder.inner
