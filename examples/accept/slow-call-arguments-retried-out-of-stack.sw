-- Two slow calls are equal by their arguments in a body's first try
-- (SW-8757), and `f ?k heavy` against `f 3000000 heavy` says that `?k` is
-- 3000000 there, though `f` ignores it. Then `down ?k` against `down 7` counts
-- down from it and runs out of stack. The body is checked again without the
-- rule, and `?k` is 7.
import Std (Eq, List, Nat)

def heavy: Nat := (0 ..< 10000).count (v => v % 7 == 0)

def f (x n: Nat): Nat := n + 0

def down (n: Nat): Nat := match n with
  | 0 => 0
  | Succ m => Nat.max (down m) 0

def pick [k: Nat] (same: f k heavy = f k heavy) (low: down k = 0): Nat := k

def picked (h: f 3000000 heavy = f 3000000 heavy) (low: down 7 = 0): Nat := pick h low
