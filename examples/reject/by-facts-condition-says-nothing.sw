-- expect-error: E-FACTS
-- `byFacts` under a condition it can't use says what to write instead: a
-- `Bool` on the left of `&&` or as the test of an `if`, or a side of a
-- named condition or a statement, each of which stands on its own. A
-- condition that shares no variable with the goal isn't mentioned.

def equation (n: Nat) (use: n = 5 → Bool): Bool := n == 5 && use (byFacts)

def member (n: Nat) (xs: List Nat) (use: n ∈ xs → Bool): Bool := n ∈ xs && use (byFacts)

def tested (n: Nat) (use: n = 5 → Bool): Bool := if n == 5 then use (byFacts) else False

def notMember (n: Nat) (xs: List Nat) (use: n ∉ xs → Bool): Bool := if n ∈ xs then False else use (byFacts)

def guarded (n: Nat) (use: n = 5 → Nat): Nat := match n with
  | k if n == 5 => use (byFacts)
  | _ => 1

def named (n: Nat) (use: n ≤ 5 → Bool): Nat := if h: n <= 5 && use (byFacts) then 1 else 0

theorem stated ∀ (n: Nat) (use: n ≤ 5 → Bool) (h: n ≤ 5 ∧ use (byFacts)): n ≤ 5 := h.left

def unrelated (n: Nat) (flag: Bool) (use: n = 5 → Bool): Bool := flag && use (byFacts)
