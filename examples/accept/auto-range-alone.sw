-- `auto` proves a membership in a range from its bounds in a file that writes
-- no `arithmetic`: the range and the `auto` load what it takes (SW-8772).
import Std (Int, List, Nat, auto)

def ofDay (n: Nat) [auto h: n ∈ 0 ..< 1440]: Nat := n / 60
def ofWeek (day: Nat) [auto h: day ∈ 0 ..< 7]: Nat := day
def ofYear (day: Int) [auto h: day ∈ 1 ..= 366]: Int := day

def hour (n: Nat) (h: n < 1440): Nat := ofDay n
def weekday (day: Nat) (h: day < 5): Nat := ofWeek day
def spring (day: Int) (from: 60 ≤ day) (to: day < 152): Int := ofYear day

theorem inside ∀ (n: Nat) (h: n < 100): n ∈ 0 ..< 100 := auto
