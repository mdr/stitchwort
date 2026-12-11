-- expect-warning: L-IF-NAME-UNUSED
-- An `if h: cond then … else …` whose `h` neither branch mentions needs no
-- name: `if cond then … else …` is the same test. The lint `if-name-unused`
-- (a hint) says so, and its fix drops `h:`.
import Std (Nat)

def larger (a b: Nat): Nat := if h: a < b then b else a

def clamp (n limit: Nat): Nat := if over: limit < n then limit else n
