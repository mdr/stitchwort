-- What the checker works out about `Pass` and `Tally` outside their home, from
-- statements made with their functions: values the home made.
namespace Out
import Home (Pass, Tally, Ticket, Tagged, Entry, aTag, Record, Visit, Booked)
import Std (Nat, List, Bag)

def grab [pass: Pass] (same: Pass.use pass 0 = Pass.use pass 0): Pass := pass

def peek [n: Nat] (tally: Tally) (same: tally.yeses = n): Nat := n

def keep [bag: Bag Nat] (same: bag.count 1 = 0): Bag Nat := bag

def nOf [pass: Pass] (tagged: Tagged pass): Nat := tagged.n

-- `pass` is worked out to be `Pass.make`.
def fromLemma: Pass := grab Pass.made

def fromInstance: Pass := Entry.entry

def fromDefault: Ticket := { seat = 1 }

-- `n` is worked out to be 0, which the lemma says and no field read does.
def yesesOfEmpty: Nat := peek Tally.empty Tally.yesesEmpty

-- A value whose type is stated with `Pass.make` is an ordinary value.

def readField: Nat := aTag.n

def inList: List Nat := [aTag, aTag].map (.n)

def toOwnFunction: Nat := nOf aTag

def compared: Bool := aTag == aTag

def updated: Nat := { aTag | n = 7 }.n

theorem inProof: Pass.use (grab Pass.made) 0 = Pass.use Pass.make 0 := byComputing

-- A library bag worked out from a lemma's statement is stated with `Bag`'s functions.
def fromBag: Bag Nat := keep (Bag.countEmpty 1)

-- The other fields of a type with a hidden field.
def seatOf (record: Record): Nat := match record with | { seat, .. } => seat + record.seat

def moved (visit: Visit): Visit := { visit | seat = visit.seat + 1 }

test "a hidden field leaves the others" := (seatOf { Record.first | seat = 2 }, (moved (Booked 3)).seat) == (4, 4)

test "the passes the home gave are used" :=
  (Pass.use fromLemma 1, Pass.use fromInstance 2, Pass.use fromDefault.pass 3) == (1, 2, 3)

test "a value typed with the home's function is read" :=
  (readField, inList, toOwnFunction, compared, updated, yesesOfEmpty) == (4, [4, 4], 4, True, 7, 0)

test "the bag a lemma fixed is the empty one" := fromBag.count 1 == 0
