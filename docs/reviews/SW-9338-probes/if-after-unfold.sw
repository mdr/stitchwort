-- `if h: c then …` picks the branch in the goal for a plain definition; after
-- `f.unfold` of a `decreasing` one it doesn't, and `match h: c with` does.
import Std (Map, Nat)

def half (n: Nat): Nat
    decreasing n
:=
  if small: n < 2 then 0 else half (n - 2) + 1

def plain (n: Nat): Nat := if n < 2 then 0 else 1

theorem plainSmall ∀ (n: Nat) (isSmall: n < 2): plain n = 0 :=
  if small: n < 2 then byComputing else (small isSmall).impossible

theorem halfSmallMatch ∀ (n: Nat) (isSmall: n < 2): half n = 0 :=
  rewrite half.unfold then
    match small: n < 2 with
      | True => byComputing
      | False => arithmetic

theorem halfSmallIf ∀ (n: Nat) (isSmall: n < 2): half n = 0 :=
  rewrite half.unfold then if small: n < 2 then byComputing else (small isSmall).impossible
