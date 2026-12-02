-- `arithmetic` takes an η-expanded function argument (`l => f.time l`) and
-- its η-reduced form (`f.time`) as the same atom, as the kernel does (SW-5622).

import Std (Char, Effect, Fail, List, Nat)

type Color = | Red | Blue

def Color.fromLetter: Char → {Fail} Color
  | 'r' => Red
  | 'b' => Blue
  | _ => Fail.fail "not a colour letter"

theorem fromLetterAtMost ∀ (letter: Char): Color.fromLetter.time letter ≤ 100 := match letter with
  | MkChar code valid =>
    match code with
      | 98 => byComputing
      | 114 => byComputing
      | _ => byComputing

theorem mapAtMost ∀ (xs: List Char):
    List.map.failTime xs Color.fromLetter (l => Color.fromLetter.time l) ≤ 101 * xs.length + 1 :=
  arithmetic [List.mapFailTimeAtMost xs Color.fromLetter Color.fromLetter.time 100 fromLetterAtMost]
