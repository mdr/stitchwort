-- Two theorems that each say what every call of `Pass.capped` is.
namespace Rooms
import Std (Bool, Nat)

abstract type Pass = { number: Nat }

def Pass.capped (most n: Nat): Nat := if n <= most then n else most

theorem Pass.cappedIs ∀ (most n: Nat): Pass.capped most n = (if n <= most then n else most) := byComputing

theorem Pass.cappedIsMin ∀ (most n: Nat): Pass.capped most n = Nat.min n most := byComputing
