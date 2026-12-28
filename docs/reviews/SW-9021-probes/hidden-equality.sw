namespace Probe

import Std (Nat, Set, Map, Float, byDecision)

-- Do two sets built in different orders count as equal? (Does `=` see the tree's shape?)
theorem setsEqual: ([1, 2, 3]: List Nat).toSet = ([3, 2, 1]: List Nat).toSet := byComputing

theorem setsEqualTest: (([1, 2, 3]: List Nat).toSet == ([3, 2, 1]: List Nat).toSet) = True := byComputing

-- `==` on `Float` is "the same double": stricter than IEEE on zeros, looser on NaN.
theorem zerosDiffer: ((0.0: Float) == -0.0) = False := byComputing

theorem nanEqualsItself: (((0.0: Float) / 0.0) == ((0.0: Float) / 0.0)) = True := byComputing
