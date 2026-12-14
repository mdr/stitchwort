-- expect-error: E-VEC-LENGTH
-- A nested spread is checked as a `Vec` literal, so its length counts: the
-- inner `[..v, ..w]` has length `m + k`, not `k + m`.
import Std (Vec)

def wrong (u: Vec a n) (v: Vec a m) (w: Vec a k): Vec a (n + (k + m)) := [..u, ..[..v, ..w]]
