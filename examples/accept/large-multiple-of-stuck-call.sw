-- A number times a call that is stuck stays as it is written, as a number times
-- a variable does, so a large number isn't counted down (SW-9455).
import Std (List, Nat)

theorem notNegative ∀ (xs: List Nat): 2.pow 64 * xs.length ≥ 0 := arithmetic

theorem notNegativeComputed ∀ (xs: List Nat): 2.pow 64 * xs.length ≥ 0 := byComputing

theorem oneMore ∀ (xs: List Nat): 2.pow 64 * (xs.length + 1) = 2.pow 64 * xs.length + 2.pow 64 := byComputing

theorem atLeastOnce ∀ (xs: List Nat): 2.pow 64 * (xs.length + 1) ≥ 2.pow 64 := arithmetic

-- So do a sum and a product of variables.
theorem ofASum ∀ (x y: Nat): 1000000 * (x + y) = 1000000 * x + 1000000 * y := arithmetic

theorem ofAProduct ∀ (x y: Nat): 1000000 * (x * y) + 1 > 1000000 * (x * y) := arithmetic

-- It is still the sum that it stands for.
theorem threeTimes ∀ (xs: List Nat): 3 * xs.length = xs.length + (xs.length + xs.length) := byComputing

theorem onceMore ∀ (xs: List Nat): xs.length + 2 * xs.length = 3 * xs.length := byComputing

theorem once ∀ (xs: List Nat): 1 * xs.length = xs.length := byComputing

-- More copies than `arithmetic` takes at once, and fewer than it refuses.
theorem fewer ∀ (xs: List Nat): 1500 * xs.length ≤ 1501 * xs.length := arithmetic

def isFive (xs: List Nat): Bool := 2.pow 64 * xs.length == 5

test "computed once the length is known" := 2.pow 64 * [1, 2].length = 36893488147419103232
test "compared" := isFive [1] = False
