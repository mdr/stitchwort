-- `auto` finds a side of a long `&&` hypothesis in a module that names
-- nothing of `Std` (SW-4518): the `auto` parameter makes the module load
-- `Bool.andLeft` and `Bool.andRight`, which the search takes the sides
-- apart with, though the source never writes them. The tenth `fine` test
-- is a call with tests of its own, so reading every test in the hypothesis
-- stops at its bound before it.
def fine (n: Nat): Bool := (n == 1 || n == 2) && (n != 7 || n == 9)

def needsTrue (b: Bool) [auto h: b = True]: Nat := 1

theorem seventhFine ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9: Nat)
    (hyp: (fine x0 && fine x1 && fine x2 && fine x3 && fine x4 && fine x5 && fine x6 && fine x7 && fine x8 && fine x9)
      = True):
    needsTrue (fine x7) = 1 :=
  byComputing
