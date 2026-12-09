-- A `DecEq` instance that `Sums` can't see: `Sums` doesn't import this
-- namespace. Unfolding its `decide` runs `deep 50000000`, deeper than the
-- evaluator allows, so trying it while guessing an instance in `Sums` would
-- stop that check with E-RESOURCE in any run that checks this namespace
-- first (SW-6361).
namespace Aside

import Std (Decidable)

type Token = | MkToken

def deep: Nat -> Nat
  | 0 => 0
  | Succ k => deep k + 1

instance Token.instDecEq: DecEq Token := {
  decide = x y =>
    if deep 50000000 == 0 then Decidable.yes (match x, y with | MkToken, MkToken => byComputing)
    else Decidable.yes (match x, y with | MkToken, MkToken => byComputing)
}
