-- expect-error: E-ARITHMETIC
-- `arithmetic` under a condition it can't use says what to write instead,
-- as `auto` does: the left side of `&&` is a `Bool` (`n == 5`, a negated
-- test, a call), or each side of a named condition stands on its own. A
-- condition that shares no variable with the goal isn't mentioned.

def small (n: Nat): Bool := n <= 5

def equation (n: Nat) (use: n ≤ 6 → Bool): Bool := n == 5 && use (arithmetic)

def negated (n: Nat) (use: n ≤ 6 → Bool): Bool := !(7 <= n) && use (arithmetic)

def call (n: Nat) (use: n ≤ 6 → Bool): Bool := small n && use (arithmetic)

def orElse (n: Nat) (use: 1 ≤ n → Bool): Bool := n == 0 || use (arithmetic)

def named (n: Nat) (use: n ≤ 6 → Bool): Nat := if h: n <= 5 && use (arithmetic) then 1 else 0

def namedEquation (n: Nat) (use: n ≤ 6 → Bool): Nat := if h: n == 5 && use (arithmetic) then 1 else 0

def through (n: Nat) (use: n ≤ 6 → Bool): Bool :=
  let same := n
  same == 5 && use (arithmetic)

def unrelated (n: Nat) (flag: Bool) (use: n ≤ 6 → Bool): Bool := flag && use (arithmetic)
