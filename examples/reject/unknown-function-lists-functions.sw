-- expect-error: E-UNKNOWN-FIELD
-- An unknown function of a type, spelt like none of its functions: a name
-- made of the same words is offered, or else the few functions there are.
namespace Example

import Std (List, SafeNat)

type Weight = { grams: Nat }

def Weight.isHeavy (weight: Weight): Bool := 100 < weight.grams

def Weight.double (weight: Weight): Weight := { grams = weight.grams * 2 }

theorem Weight.doubleGrams ∀ (weight: Weight): weight.double.grams = weight.grams * 2 := byComputing

def safe (n: Nat): Option SafeNat := SafeNat.parse n

def weighed (n: Nat): Weight := Weight.parse n

theorem sameWords ∀ (xs ys: List Nat): (xs ++ ys).length = xs.length + ys.length := List.appendLength xs ys

-- Too many functions to list.
def gathered (xs: List Nat): Nat := List.gather xs
