-- expect-error: E-TYPE-MISMATCH
-- `allFit xs` proves a proposition with a name, which opens to a `∀`. In the
-- first theorem what it gives for one number is an equation, as expected, so
-- the error says that arguments were left out. In the second it is another
-- thing altogether, and the error says nothing of them.
import Std (Nat, List)

def Fits (xs: List Nat): Prop := ∀ (n: Nat) => n ∈ xs → n = n

theorem allFit ∀ (xs: List Nat): Fits xs := (n member => byComputing)

theorem oneNumber ∀ (xs: List Nat) (m: Nat): m = 3 := allFit xs

theorem either ∀ (xs: List Nat) (m: Nat): m = 3 ∨ m = 4 := allFit xs
