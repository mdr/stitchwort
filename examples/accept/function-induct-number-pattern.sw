-- `f.induct` where the definition calls itself on a variable that an arm has
-- matched to a number literal, or to a value with one in it (SW-9281): the
-- hypothesis is about the literal, and its proof says the variable, a part
-- of the argument, as the definition does.
import Std (Char, List, Nat)

def steps (n: Nat) (again: Bool): Nat := match n with
  | 0 => 0
  | Succ m =>
    match m with
      | 7 => steps m again
      | _ => 1

theorem stepsAtMostOne ∀ (n: Nat) (again: Bool): steps n again ≤ 1 := match induct (steps n again) with
  | eq1 _ => arithmetic
  | eq2Alt1 _ ih => ih
  | eq2Alt2 _ _ _ => arithmetic

-- Characters.
def endsQuoted (text: List Char): Nat := match text with
  | [] => 0
  | [_, ..rest] =>
    match rest with
      | ['a', '"'] => endsQuoted rest
      | _ => 1

theorem endsQuotedAtMostOne ∀ (text: List Char): endsQuoted text ≤ 1 := match induct (endsQuoted text) with
  | eq1 => arithmetic
  | eq2Alt1 _ ih => ih
  | eq2Alt2 _ _ _ => arithmetic

-- A `match` that isn't the last step: the hypothesis takes `m = 7`.
def under (n: Nat): Nat := match n with
  | 0 => 0
  | Succ m =>
    1
      + (match m with
        | 7 => under m
        | _ => 1)

theorem underSmall ∀ (n: Nat): under n ≤ n + 1 := match induct (under n) with
  | eq1 => arithmetic
  | eq2 m ih =>
    match m with
      | 7 => arithmetic [ih byComputing]
      | _ => arithmetic
