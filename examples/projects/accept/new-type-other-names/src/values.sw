-- Built by the new name, and by the full one. Where a type is written the
-- name is still the type.
namespace Counts.Values

import Std (Fail, List)
import Counts (Voter as Elector, Named as Called)

def renamed: Elector := Elector 3
def qualified: Elector := Counts.Voter 3
def byName: Elector := Elector (value := 3)
def called: Called Nat := Called 3
def passed: List Elector := [1, 2].map Elector
def passedQualified: List Elector := [1, 2].map Counts.Voter
def passedCalled: List (Called Nat) := [1, 2].map Called
def inferred (n: Nat): Nat :=
  let elector := Elector n
  let called := Called n
  elector.value + called.value

def small (n: Nat): {Fail} Nat := if n > 3 then Fail.fail "large" else n
def argumentRuns (n: Nat): {Fail} Elector := Elector (small n)

def theType: Type := Counts.Voter
def ofAType: Type := Called Nat
def former: Type → Type := Called

theorem etaIs ∀ (elector: Elector): Elector elector.value = elector := byComputing
theorem sameNumber ∀ (a b: Nat) (same: Elector a = Counts.Voter b): a = b := byFacts

test "built" := [renamed, qualified, byName] == [Elector 3, Elector 3, Elector 3]
test "passed" := passed == passedQualified
test "inferred" := inferred 4 + called.value + passedCalled.length == 13
test "an argument that runs" := (Fail.orElse (Elector 0) (() => argumentRuns 2)).value == 2
