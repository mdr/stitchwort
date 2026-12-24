-- Uses of `Pass` outside its home that the checker works out and no program computes.
namespace Out
import Home (Pass, Ticket, Holds, Entry)
import Std (Nat, Bag, Exists)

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

-- A library bag worked out from a lemma's statement is stated with `Bag`'s functions.

def fromLemma: Bag Nat := keep (Bag.countEmpty 1)

test "the passes the home gave are used" :=
  (Pass.use fromFunction 1, Pass.use fromInstance 2, Pass.use fromDefault.pass 3) == (1, 2, 3)

test "the bag a lemma fixed is the empty one" := fromLemma.count 1 == 0
