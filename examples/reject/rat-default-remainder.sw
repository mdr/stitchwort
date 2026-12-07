-- expect-error: E-TYPE-MISMATCH
-- With nothing saying their type, decimals are `Rat`s, and `%` doesn't steer
-- that to `Float`: `Rat` has no `%`, and the note says how to ask for a
-- `Float` (docs/proposals/rat-default-decimals.md §4.2).
test "remainder" := 5.5 % 2.0 == 1.5
