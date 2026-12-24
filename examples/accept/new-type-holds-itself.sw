-- The derived `==`, order and text of a `new` type that holds itself, and of
-- one declared last among types that refer to each other. Its order is its
-- constructor's, as a record's is, not stated through its value's, which
-- would need it first (SW-7759).

import Std (List, Nat)

type Rose = new List Rose

test "equal" := Rose [Rose []] == Rose [Rose []]
test "ordered by the lists" := Rose [] < Rose [Rose []]
test "text" := "${Rose [Rose []]}" == "[Rose []]"

type Step = | Say (n: Nat) | Inner (steps: Steps)
type Steps = new List Step

test "a new type last in its group" := Steps [Say 1] < Steps [Say 2]
test "and what it is defined with" := Inner (Steps [Say 1]) < Inner (Steps [Say 1, Say 0])
test "sorted" := [Steps [Say 2], Steps []].sort == [Steps [], Steps [Say 2]]
