-- Two bags with the same items are equal, though the maps of counts inside them
-- are laid out differently: `byComputing`, `byDecision` and `auto` go by the
-- type's own equality where the two aren't the same data (SW-5569).
import Std (Bag, Map, Nat, Set, auto, byDecision)

theorem bags: [1, 2].toBag = [2, 1].toBag := byComputing

theorem sets: [1, 2].toSet = [2, 1].toSet := byComputing

theorem maps: ([(1, 2), (3, 4)].toMap: Map Nat Nat) = [(3, 4), (1, 2)].toMap := byComputing

theorem decided: [1, 2].toBag = [2, 1].toBag := byDecision

theorem found: [1, 2].toSet = [2, 1].toSet := auto
