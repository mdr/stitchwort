-- expect-warning: W-UNREACHABLE
-- `Succ`s on a variable the source has no name for are shown as a sum: for
-- the last arm `h` is `n✝ + 3 = 2`, not `Succ (Succ (Succ n✝)) = 2`
-- (SW-7449). One the pattern names keeps the pattern's form.
def small (n: Nat) (h: n = 2): Nat := match n with
  | Zero => 0
  | Succ Zero => 1
  | Succ (Succ Zero) => 2
  | Succ (Succ (Succ _)) => 3

def named (n: Nat) (h: n = 2): Nat := match n with
  | Zero => 0
  | Succ Zero => 1
  | Succ (Succ Zero) => 2
  | Succ (Succ (Succ more)) => more
