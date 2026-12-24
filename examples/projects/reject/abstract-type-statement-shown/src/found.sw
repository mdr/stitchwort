-- What the checker finds without its being named is passed over when its statement
-- shows a `Ballot`'s insides, so each of these fails as if the home had not declared it.
namespace Found
import Urn (Ballot, IsMarked, marks)
import Std (auto, Nat, Option)

def grabAuto [ballot: Ballot] [auto h: IsMarked ballot]: Ballot := ballot

def grabEqual [ballot: Ballot] (from: Ballot) (same: from = ballot): Ballot := ballot

-- an instance
def viaAuto: Ballot := grabAuto

-- a reading
def viaReading (ballot: Ballot): Option Ballot := if h: ballot.isMarked then Some (grabEqual ballot h.read) else None

-- a rule set's member
def viaRules (h: Ballot.make = Ballot.make): Ballot := grabEqual _ (rewrite repeatedly [marks] at h)

-- a congruence lemma
theorem viaCongruence ∀ (ballot: Ballot) (f g: Nat → Nat):
    (∀ (x: Nat) => f x = g x) → ballot.sumBelow (x => f x) = ballot.sumBelow (x => g x) :=
  h => rewrite h

-- No message suggests a hidden name: `isMarkedReads` is one letter from this.
def viaTypo (ballot: Ballot): Nat := ballot.isMarkedRead
