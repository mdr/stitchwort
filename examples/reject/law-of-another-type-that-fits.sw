-- expect-error: E-TYPE-MISMATCH
-- `Rule.fromOdd` says it of a `List`, and here it is wanted of a `Char`. `Rule.Seen` doesn't use its type, so the law
-- fits all the same, and the note names it. `Rule.Every` does use its type, so for `every` there is no law to name. (SW-8866)
import Std (Char, List, Nat)

def Even (n: Nat): Prop := n * 2 = 4

def Odd (n: Nat): Prop := n * 2 = 6

def Rule.Seen (u: Type) (n: Nat): Prop := n = n

def Rule.Every (u: Type) (n: Nat): Prop := ∀ (x: u) => x = x ∧ n = n

theorem Rule.fromEven ∀ (even: Even n): Rule.Seen Nat n := byComputing

theorem Rule.fromOdd ∀ (odd: Odd n): Rule.Seen (List Nat) n := byComputing

theorem Rule.everyEven ∀ (even: Even n): Rule.Every Nat n := x => (byComputing, byComputing)

theorem Rule.everyOdd ∀ (odd: Odd n): Rule.Every (List Nat) n := x => (byComputing, byComputing)

theorem seen ∀ (n: Nat) (odd: Odd n): Rule.Seen Char n := Rule.fromEven odd

theorem every ∀ (n: Nat) (odd: Odd n): Rule.Every Char n := Rule.everyEven odd
