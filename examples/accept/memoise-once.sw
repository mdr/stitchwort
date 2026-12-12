-- `Function.memoiseOn` bound once does `f`'s work once per key, however often
-- the function is called (SW-6612). `memoise_once_calls_f_once_per_key` in
-- `crates/cli/tests/running/run.rs` counts `slow`'s lambda in the profile:
-- 250 calls (5 keys of 50 steps), not the 5,000 of 100 plain calls.

import Std (Function, List, Nat, Set)

def slow (n: Nat): Nat := (0 ..< 50).map (i => i + n) |> .sum

def once: Nat → Nat := Function.memoiseOn (0 ..< 5).toSet slow

def total (calls: Nat): Nat := (0 ..< calls).map (i => once (i % 5)) |> .sum

def main(): {IO} () := IO.print "${total 100}"

test "memoised totals" := total 100 == 132500
