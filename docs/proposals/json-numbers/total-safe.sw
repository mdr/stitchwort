-- Sample for json-numbers.md, §2: the day-one cost. total-nat.sw with
-- `SafeNat` in the marked types, as option (e) asks. Reading costs nothing;
-- each computed number that goes out needs a test, and the author decides
-- what a failed test means.
namespace TotalSafe

import Std (Fail, List, Nat, Option, SafeNat)

-- @[json]
type Parcel = { id: SafeNat, grams: SafeNat }

-- @[json]
type Total = { parcels: SafeNat, grams: SafeNat }

--| The number as one that can be sent, stopping the request if it is too large.
def sendable (what: Text) (n: Nat): {Fail} SafeNat := (SafeNat.ofNat n).orFail "${what} is too large to send"

def total (parcels: List Parcel): {Fail} Total := {
  parcels = sendable "the number of parcels" parcels.length,
  grams = sendable "the total weight" (parcels.sumBy .grams.value)
}

-- Without a helper, and keeping the `Option` for the caller to deal with.
def totalGrams (parcels: List Parcel): Option SafeNat := SafeNat.ofNat (parcels.sumBy .grams.value)

test "two parcels" := (totalGrams [{ id = 1, grams = 1200 }, { id = 2, grams = 800 }]) == Some 2000

test "a total past the bound is refused, not sent" :=
  (totalGrams [{ id = 1, grams = 9007199254740991 }, { id = 2, grams = 1 }]) == None
