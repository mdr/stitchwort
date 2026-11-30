-- A range over `new` fields in a method, in a namespace (SW-5350, from
-- AoC 2018 day 4).
namespace NewTypeRangeMethod
import Std (List, Nat)

type GuardId = new Nat
type Minute = new Nat
type Nap = { guard: GuardId, asleep: Minute, awake: Minute }

def Nap.minutes (nap: Nap): List Minute := nap.asleep ..< nap.awake

test "minutes" := ({ guard = GuardId 1, asleep = Minute 2, awake = Minute 4 }: Nap).minutes == [Minute 2, Minute 3]

def byHand (nap: Nap): List Minute := (nap.asleep.value ..< nap.awake.value).map Minute
