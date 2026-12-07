-- Two calls of one definition whose arguments unify only by solving an
-- ordinary unknown, where the calls take millions of steps to unfold: the
-- unknown is not solved from the arguments, since a later comparison may
-- solve it otherwise. `f ?k heavy` against `f 5 heavy`, where `f` ignores
-- its first argument, leaves `?k` to `seven`, which says 7 (SW-6198
-- review, F1).
import Std (Eq, List, Nat)

def heavy: Nat := (0 ..< 10000).count (v => v % 7 == 0)

def f (x n: Nat): Nat := n + 0

def pick [k: Nat] (same: f k heavy = f k heavy) (seven: k = 7): Nat := k

def picked (h: f 5 heavy = f 5 heavy): Nat := pick h byComputing
