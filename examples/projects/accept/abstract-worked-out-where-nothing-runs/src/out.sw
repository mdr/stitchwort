-- Uses of `Pass` outside its home that the checker works out and no program computes.
namespace Out
import Home (Pass, Ticket, Holds, Entry, Tagged, Seat, aTag, aSeat, tagWith)
import Std (Nat, List, Bag, Exists)

def grab [pass: Pass] (same: Pass.use pass 0 = Pass.use pass 0): Pass := pass

def grabMade [pass: Pass] (same: Pass.make = pass): Pass := pass

def count (n: Nat) (same: Pass.use Pass.make 0 = Pass.use Pass.make 0): Nat := n

def keep [bag: Bag Nat] (same: bag.count 1 = 0): Bag Nat := bag

-- Where nothing runs, `grab`'s `pass` may be worked out to be `Token`.

theorem inStatement: Pass.use (grab Pass.shown) 0 = Pass.use (grab Pass.shown) 0 := byComputing

theorem inProof: 0 = 0 :=
  let pass := grab Pass.shown
  byComputing

def inProofArgument: Nat := count 3 (rewrite Pass.makeIs then Pass.shown)

def inProposition: Prop := Pass.use (grab Pass.shown) 0 = 0

theorem inWitness: ∃ (pass: Pass) => Pass.use pass 0 = Pass.use pass 0 := Witness _ Pass.shown

-- What the home gives a program is behind the home's names.

def fromFunction: Pass := grabMade byComputing

def fromInstance: Pass := Entry.entry

def fromDefault: Ticket := { seat = 1 }

def fromIndex [pass: Pass] (held: Holds pass): Pass := match held with | Held => pass

-- A value the home gave out whose type is stated with `Token` passes `Token` to every
-- function that takes one: none of these computes with it.

def nOf [pass: Pass] (tagged: Tagged pass): Nat := tagged.n

def rowOf [pass: Pass] (seat: Seat pass): Nat := match seat with | Row n => n

def readField: Nat := aTag.n

def inList: List Nat := [aTag, aTag].map (.n)

def takenApart: Nat :=
  let { n, .. } := aTag
  n

def matched: Nat := match aSeat with | Row n => n

def toOwnFunction: Nat := nOf aTag + rowOf aSeat

def partlyApplied: Nat :=
  let make := tagWith 1
  (make 2).n

def compared: Bool := aTag == aTag

def shown: Text := "${aTag}"

def updated: Nat := { aTag | n = 7 }.n

test "values typed with the constructor are read" :=
  (readField, inList, takenApart, matched, toOwnFunction, partlyApplied, compared, updated)
    == (4, [4, 4], 4, 5, 9, 3, True, 7)

-- A library bag worked out from a lemma's statement is stated with `Bag`'s functions.

def fromLemma: Bag Nat := keep (Bag.countEmpty 1)

test "the passes the home gave are used" :=
  (Pass.use fromFunction 1, Pass.use fromInstance 2, Pass.use fromDefault.pass 3) == (1, 2, 3)

test "the bag a lemma fixed is the empty one" := fromLemma.count 1 == 0
