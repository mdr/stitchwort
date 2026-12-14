-- expect-error: E-AUTO-NONE
-- A dependent `if` whose branch nothing decides: the error names the whole
-- `if`, as the proposition the `Bool` test needed.
def A (n: Nat) (h: 3 < n): Nat := n - 3

def P (n: Nat): Prop := if h: 3 < n then A n h = 1 else ∃ (m: Nat) => m + n = 7

def t (n: Nat): Bool := P n
