-- expect-error: E-TYPE-MISMATCH
-- `byComputing` on an `∧` whose parts are each proved by computing is told how
-- they are put together; one with a part that isn't, is not.
theorem parts ∀ (n: Nat): n + 0 = n ∧ 0 + n = n := byComputing

theorem three ∀ (n: Nat): n + 0 = n ∧ 0 + n = n ∧ n = n := byComputing

theorem closed: 1 + 1 = 2 ∧ 2 + 1 = 3 := byComputing

theorem notAll ∀ (n m: Nat): n + 0 = n ∧ n + m = m + n := byComputing
