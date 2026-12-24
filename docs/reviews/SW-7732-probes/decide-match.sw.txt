import Std (Nat, List, Option, Decidable)

type Box (a: Prop): Type = | MkBox (h: a)

-- control: the leaf names the proof the instance is about
def control (q: 0 < 3 → Prop) (k: 0 < 3) [auto d: Decidable (q k)] (bs: List (Box (0 < 3))): Option (Box (0 < 3)) :=
  let holds := match | MkBox h => q k
  bs.find holds

-- the leaf names the constructor's proof field: `q h` is `q k` by rule I
def field (q: 0 < 3 → Prop) (k: 0 < 3) [auto d: Decidable (q k)] (bs: List (Box (0 < 3))): Option (Box (0 < 3)) :=
  let holds := match | MkBox h => q h
  bs.find holds
