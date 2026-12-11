-- A `matches` gives a `Bool`, so its alternatives are checked as `Bool`s
-- even where no type is expected of it yet (a pipe into it): a comparison
-- that mentions nothing its pattern binds reads as the `Bool` test, as in a
-- `match` expected to give a `Bool`, not as a proposition (SW-6545).
import Std (Nat, List, Bool)

def lastIsSeven (name: Nat) (found: List Nat): Bool :=
  found
    |> matches
      | [] => name != 7
      | [x, y, .._] => x == y

def belowSeven (name: Nat) (found: List Nat): Bool :=
  found
    |> matches
      | [] => name < 7
      | [1, .._] => name in [1, 2]

test "a comparison with no pattern variable" := lastIsSeven 3 [] && !lastIsSeven 7 []
test "beside one with" := lastIsSeven 7 [4, 4] && !lastIsSeven 7 [4]
test "order and membership" := belowSeven 1 [] && !belowSeven 9 [1] && !belowSeven 1 [5]
