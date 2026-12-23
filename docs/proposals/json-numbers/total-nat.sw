-- Sample for json-numbers.md, §2: the day-one cost. A service function that
-- adds up the grams of some parcels and answers with the total, with `Nat`
-- in the marked types. total-safe.sw is the same with `SafeNat`.
namespace TotalNat

import Std (List, Nat)

-- @[json]
type Parcel = { id: Nat, grams: Nat }

-- @[json]
type Total = { parcels: Nat, grams: Nat }

def total (parcels: List Parcel): Total := { parcels = parcels.length, grams = parcels.sumBy .grams }

test "two parcels" := (total [{ id = 1, grams = 1200 }, { id = 2, grams = 800 }]).grams == 2000
