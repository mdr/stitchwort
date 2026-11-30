--| A turn as the seeded handler runs it is `resolve` with that seed's dice.
--| `step` draws one number (`next`) exactly once, so the handler computes, and this
--| holds by `byComputing`. It is why the invariants (Walls.sw, HitPoints.sw, Floor.sw,
--| Occupancy.sw) can be proved about the pure `resolve`, for every seed.

namespace Rogue.Proofs
import Rogue (..)

theorem withSeedStep ∀ (seed: Nat) (state: State) (command: Command):
    withSeed seed (() => step state command) = resolve { seed = lcg seed / 65536 } state command :=
  byComputing
