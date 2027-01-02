-- expect-error: E-TYPE-MISMATCH
-- As a side of an equation with a proposition a `Bool` isn't read as one, and a
-- `Nat` never is, also where the parameter's type comes later (SW-9437).
import Std (List, Nat, Bool)

type Seat = { taken: Bool, rank: Nat }

theorem side ∀ (q: Prop) (xs: List Seat): List.All (s => q = s.taken) xs := ?

theorem number ∀ (xs: List Seat): List.All (s => s.rank) xs := ?
