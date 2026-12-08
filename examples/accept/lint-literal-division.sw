-- expect-warning: L-LITERAL-DIVISION
-- `1 / 2` and `7 / 2` have nothing saying their type, so they are `Nat`'s
-- division, which rounds down: the tests below hold `0` and `3`, not a half
-- and three and a half. The lint `literal-division` says so; saying the type,
-- `(1 / 2: Rat)` or `(7 / 2: Nat)`, is the author's call.
test "a half rounds down to zero" := 1 / 2 == 0

test "seven halves round down to three" := 7 / 2 == 3
