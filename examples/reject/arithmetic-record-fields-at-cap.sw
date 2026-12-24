-- expect-error: E-ARITHMETIC
-- Eight records of eight proof fields are the 64 `arithmetic` reads: all of
-- them were read, so the message doesn't say that some weren't.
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

theorem lastIsSmaller ∀ (x1 x2 x3 x4 x5 x6 x7 x8: Eight): x8.n ≤ 4 := arithmetic
