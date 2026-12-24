-- expect-error: E-CASES

-- `rewrite h at k` turns `k: n = 0` into `k: m = 0`, and `cases` then works
-- from it. It may use what `k` says and no more: `m = 1` contradicts it.
theorem moved ∀ (n m: Nat) (h: n = m) (k: n = 0): m = 1 := rewrite h at k then cases
