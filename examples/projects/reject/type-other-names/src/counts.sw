namespace Counts

import Std (Nat)

type Pair = { first: Nat, second: Nat }

type Small = { size: Nat, fits: size < 10 }

type Shape = | Circle (radius: Nat) | Dot
