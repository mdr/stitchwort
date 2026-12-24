-- A ballot whose home declares things the checker looks for by itself, each stated
-- with what a ballot is made of.
namespace Urn
import Std (Nat, Bool, Decidable)

abstract type Ballot = | Marked | Blank

type IsMarked: Ballot → Prop = | Is: IsMarked Marked

def Ballot.make: Ballot := Marked

def Ballot.isMarked (ballot: Ballot): Bool := match ballot with
  | Marked => True
  | Blank => False

def Ballot.sumBelow (ballot: Ballot) (f: Nat → Nat): Nat := match ballot with
  | Marked => f 1
  | Blank => 0

@[reading]
theorem Ballot.isMarkedReads ∀ (ballot: Ballot): ballot.isMarked ↔ ballot = Marked :=
  { forward = h => match ballot with | Marked => byComputing, backward = h => rewrite h }

instance decIsMarked: Decidable (IsMarked Marked) := { holds = True, sound = h => Is, complete = h => byComputing }

theorem Ballot.makeIs: Ballot.make = Marked := byComputing

theorem Ballot.sumBelowCongMem ∀ [f1 f2: Nat → Nat] (ballot: Ballot):
    (∀ (x: Nat) => ballot = Marked → f1 x = f2 x) → ballot.sumBelow f1 = ballot.sumBelow f2 :=
  same =>
    match ballot with
      | Marked => same 1 byComputing
      | Blank => byComputing

rules marks := [Ballot.makeIs]
