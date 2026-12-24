-- expect-error: E-ARITHMETIC
-- `arithmetic` reads at most 64 proof fields of the records in scope. Nine
-- records of eight make 72, so the last one's bound isn't read, and the
-- message says to name or list it.
import Std (Nat)

type Eight = {
  n: Nat,
  a: 0 ≤ n,
  b: 0 ≤ n + 1,
  c: 0 ≤ n + 2,
  d: 0 ≤ n + 3,
  e: 0 ≤ n + 4,
  f: 0 ≤ n + 5,
  g: 0 ≤ n + 6,
  top: n ≤ 5
}

theorem lastIsSmall ∀ (x1 x2 x3 x4 x5 x6 x7 x8 x9: Eight): x9.n ≤ 5 := arithmetic
