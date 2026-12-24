-- Experiment for typed-database.md, §5: a fake that is honest about a unique
-- key and a foreign key, answering as the database would.
namespace Probe

import Std (Bool, List, Map, Nat, Option, Result, Text)

type ParcelId = new Nat
type CourierId = new Nat
type Parcel = { tracking: Text, grams: Nat, courier: Option CourierId }
type Courier = { name: Text }

type Clash = | Taken (constraint: Text) | Missing (constraint: Text)

--| The model: a primary key is a map's key, so it is unique by its type.
type Depot = { parcels: Map Nat Parcel, couriers: Map Nat Courier, next: Nat }

def Depot.insert (depot: Depot) (parcel: Parcel): Result (Depot, ParcelId) Clash :=
  if depot.parcels.values.any (other => other.tracking == parcel.tracking) then Err (Taken "parcels_tracking_key")
  else
    match parcel.courier with
      | Some courier =>
        if depot.couriers.contains courier.value then
          Ok ({ depot | parcels = depot.parcels.insert depot.next parcel, next = depot.next + 1 }, ParcelId depot.next)
        else Err (Missing "parcels_courier_fkey")
      | None =>
        Ok ({ depot | parcels = depot.parcels.insert depot.next parcel, next = depot.next + 1 }, ParcelId depot.next)

def empty: Depot := { parcels = Map.empty, couriers = Map.empty, next = 1 }
def tea: Parcel := { tracking = "SW1", grams = 1200, courier = None }

test "the same tracking code twice is the clash a database would report" := match empty.insert tea with
  | Ok (depot, _) => (depot.insert tea).map .snd == Err (Taken "parcels_tracking_key")
  | Err _ => False

test "a courier that isn't there" :=
  (empty.insert { tea | courier = Some (CourierId 9) }).map .snd == Err (Missing "parcels_courier_fkey")
