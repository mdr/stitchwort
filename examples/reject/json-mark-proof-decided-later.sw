-- expect-error: E-MARK-FIELD
-- The mark needs `decideClean` for the proof field, and `decideClean` converts
-- the marked type, so each waits for the other: the error names the instance.
import Std (Decidable, Json, Nat, SafeNat, Text)

def Clean (n: Nat): Prop := ∀ (k: Nat) => n = n

def always (write: Parcel → Text) (n: Nat): Decidable (Clean n) := Decidable.yes (_ => byComputing)

instance decideClean (n: Nat): Decidable (Clean n) := always Json.encodeText n

@[json]
type Parcel = { weight: SafeNat, fits: Clean weight.value }
