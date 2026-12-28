-- An `[auto]` argument about an `if` is proved by the cases of its test, each
-- with what the test says (SW-8772).
import Std (Bool, Int, List, Nat)

def percent (n: Nat) [auto h: n ∈ 0 ..< 100]: Nat := n
def below (n: Nat) [auto h: n < 100]: Nat := n
def signed (n: Int) [auto h: n ∈ -500 ..= 500]: Int := n

def literals (loud: Bool): Nat := percent (if loud then 80 else 5)
def tested (n: Nat): Nat := percent (if n < 50 then n + 10 else 7)
def named (n: Nat): Nat := percent (if h: n < 50 then n + 10 else 7)
def compared (n: Nat): Nat := below (if n < 50 then n + 10 else 7)
def clamped (n: Int): Int :=
  signed
    (if n < -500 then -500
     else if 500 < n then 500
     else n)
def inAnArm (n: Nat): Nat := match n with
  | 0 => 0
  | Succ k => percent (if k < 100 then k else 99)
