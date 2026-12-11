-- A decision is warned about only against a reading whose constraints its
-- own context can satisfy: `List.isDistinctIff` needs an `Ord`, which this
-- instance under `DecEq` alone lacks, and it already follows
-- `List.noRepeatsIff`. No W-DECISION-TEST.
import Std (List, DecEq)

instance myDistinct [auto eq: DecEq a] (xs: List a): Decidable (List.Distinct xs) :=
  { holds = List.noRepeats xs, sound = (List.noRepeatsIff xs).forward, complete = (List.noRepeatsIff xs).backward }
