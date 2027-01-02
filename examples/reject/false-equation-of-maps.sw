-- expect-error: E-REFL
-- The maps are shown, and that the statement is false is said, whatever the
-- size of the proofs in them (SW-9408).
import Std (Map, Nat)

def doubledMap (turns: Nat): Map Nat Nat := match turns with
  | Zero => Map.empty
  | Succ fewer => (doubledMap fewer).insert 1 turns

theorem wrong: doubledMap 20 = Map.empty.insert 1 3 := byComputing
