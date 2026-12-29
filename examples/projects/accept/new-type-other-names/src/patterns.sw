-- Taken apart by the new name, and by the full one.
namespace Counts.Patterns

import Std (List, Option)
import Counts (Voter as Elector, Named as Called)

def renamed: Elector → Nat
  | Elector n => n

def qualified: Elector → Nat
  | Counts.Voter n => n

def inLet (elector: Elector): Nat :=
  let Elector n := elector
  n

def nested: (Elector, Called Nat) → Nat
  | (Elector 0, _) => 7
  | (Elector (Succ n), Called m) => n + m

def inOption: Option Elector → Nat
  | Some (Counts.Voter n) => n
  | None => 0

def each (electors: List Elector): List Nat := electors.map (match | Elector n => n)

theorem renamedIs ∀ (elector: Elector): renamed elector = elector.value := cases

test "taken apart" := renamed (Elector 3) + qualified (Elector 4) + inLet (Elector 5) == 12
test "nested" := nested (Elector 0, Called 2) + nested (Elector 3, Called 2) + inOption (Some (Elector 1)) == 12
test "each" := each [Elector 1, Counts.Voter 2] == [1, 2]
