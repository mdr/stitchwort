-- expect-error: E-REFL
-- A false `∀` claim about a cost. The counterexample's `left:` and
-- `right:` are the sides' values at the instance named (count = 0); note 2
-- gives the left side as a function of `count` (SW-7088).
import Std (Array, Nat)

theorem replicateTimeOff ∀ (count: Nat): Array.replicate.time count 0 = count + 2 := byComputing
