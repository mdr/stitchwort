-- More one-sided splits than `arithmetic` as `auto`, `cases` and a premise of
-- `rewrite` ask it made at first: each `x ≠ 0` is two cases, and one of them is
-- closed at once. `arithmetic` alone never counted those
-- (arithmetic-many-nonzero-facts.sw). Where all else fails, neither do they (SW-8016).
import Std (Bool, Nat, auto)

theorem byAuto ∀ (a b c d e f g: Nat)
    (ha: a ≠ 0)
    (hb: b ≠ 0)
    (hc: c ≠ 0)
    (hd: d ≠ 0)
    (he: e ≠ 0)
    (hf: f ≠ 0)
    (hg: g ≠ 0):
    7 ≤ a + b + c + d + e + f + g :=
  auto

theorem byArithmetic ∀ (a b c d e f g: Nat)
    (ha: a ≠ 0)
    (hb: b ≠ 0)
    (hc: c ≠ 0)
    (hd: d ≠ 0)
    (he: e ≠ 0)
    (hf: f ≠ 0)
    (hg: g ≠ 0):
    7 ≤ a + b + c + d + e + f + g :=
  arithmetic

theorem byCases ∀ (t: Bool) (a b c d e f g: Nat)
    (ha: a ≠ 0)
    (hb: b ≠ 0)
    (hc: c ≠ 0)
    (hd: d ≠ 0)
    (he: e ≠ 0)
    (hf: f ≠ 0)
    (hg: g ≠ 0):
    (if t then 7 else 6) ≤ a + b + c + d + e + f + g :=
  cases

def pick (n: Nat): Nat := if 7 ≤ n then 1 else 0

theorem picked ∀ (n: Nat) (h: 7 ≤ n): pick n = 1 := cases

theorem byRewrite ∀ (a b c d e f g: Nat)
    (ha: a ≠ 0)
    (hb: b ≠ 0)
    (hc: c ≠ 0)
    (hd: d ≠ 0)
    (he: e ≠ 0)
    (hf: f ≠ 0)
    (hg: g ≠ 0):
    pick (a + b + c + d + e + f + g) = 1 :=
  rewrite picked

def need (n: Nat) [auto h: 7 ≤ n]: Nat := n

def argument (a b c d e f g: Nat)
    (ha: a ≠ 0)
    (hb: b ≠ 0)
    (hc: c ≠ 0)
    (hd: d ≠ 0)
    (he: e ≠ 0)
    (hf: f ≠ 0)
    (hg: g ≠ 0):
    Nat :=
  need (a + b + c + d + e + f + g)
