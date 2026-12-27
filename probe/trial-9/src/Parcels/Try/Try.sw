namespace Parcels.Try
import Parcels.Carrier (..)
import Std (Clock, Env, Fail, IO, Net, Secret)
import Std.Http (Client, Origin)

--| Asks the carrier for a few shipments, and prints what came.
def main(): {IO, Fail} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let carrier := Origin.fromEnv "CARRIER_URL"
      let key := (Secret.fromEnv "CARRIER_KEY").orFail "CARRIER_KEY isn't set"
      Client.overNet (() =>
        Client.signedIn carrier key (header := "x-api-key") (() =>
          ["shp_001", "shp_004", "shp_nope", "shp_slow", "shp_busy", "", "a/b"].forEach (number =>
            IO.print "${number}: ${parcel carrier number}"))))))
