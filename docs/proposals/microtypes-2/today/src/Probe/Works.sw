namespace Probe.Works

import Std (Add, List, Map, Nat, Option, Show)

-- An isolated id, today's spelling: a one-field record.
type GuardId = { value: Nat }

type BadgeId = { value: Nat }

instance GuardId.instShow: Show GuardId := Show.fromText (g => "#${g.value}")

def ten: GuardId := { value = 10 }

def naps: Map GuardId Nat := Map.fromList [({ value = 10 }, 50), ({ value = 99 }, 30)]

test "literal and equality" := ten == { value = 10 }
test "ordering" := ten < ({ value = 99 }: GuardId)
test "map key" := naps.get { value = 99 } == Some 30
test "printing" := "guard ${ten}" == "guard #10"

-- A unit with addition, today's spelling: the record plus a hand-written
-- `Add` instance, laws included.
type Seconds = { value: Nat }

type Minutes = { value: Nat }

def Seconds.plus (a b: Seconds): Seconds := { value = a.value + b.value }

theorem Seconds.zeroPlus ∀ (x: Seconds): Seconds.plus { value = 0 } x = x := Seconds.ext _ _ byComputing

theorem Seconds.plusAssoc ∀ (x y z: Seconds): Seconds.plus (Seconds.plus x y) z = Seconds.plus x (Seconds.plus y z) :=
  Seconds.ext _ _ (Nat.addAssoc x.value y.value z.value)

theorem Seconds.plusComm ∀ (x y: Seconds): Seconds.plus x y = Seconds.plus y x :=
  Seconds.ext _ _ (Nat.addComm x.value y.value)

instance Seconds.instAdd: Add Seconds :=
  { zero = { value = 0 }
  , add = Seconds.plus
  , zeroAdd = Seconds.zeroPlus
  , assoc = Seconds.plusAssoc
  , comm = Seconds.plusComm
  }

instance Seconds.instShow: Show Seconds := Show.fromText (s => "${s.value} s")

def five: Seconds := { value = 5 }

def Minutes.toSeconds (m: Minutes): Seconds := { value = m.value * 60 }

test "addition" := five + five == { value = 10 }
test "comparison" := five < five + five
test "sum of a list" := [five, five, five].sumBy (s => s) == { value = 15 }
test "printing seconds" := "${five + five}" == "10 s"
test "conversion" := five + Minutes.toSeconds { value = 2 } == { value = 125 }

-- A theorem about `Seconds`: does it reuse `Nat`'s facts?
theorem Seconds.addValue ∀ (a b: Seconds): (a + b).value = a.value + b.value := byComputing

theorem Seconds.leAdd ∀ (a b: Seconds): a.value ≤ (a + b).value := arithmetic
