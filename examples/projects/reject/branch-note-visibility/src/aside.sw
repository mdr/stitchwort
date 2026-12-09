-- Names one of a library definition's generated equations, which makes
-- them all, in a namespace `Proof` can't see.
namespace Aside

import Std (List, Option, Bool, Pair)

theorem picked ∀ (state: Pair Nat Bool) (unique: state.snd): List.maxUniqueByResult state = Some state.fst :=
  List.maxUniqueByResult.eq.true state unique
