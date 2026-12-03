import Std (Text, Char, List, Nat)
theorem ok1 ∀ (c: Char): MkChar c.code c.valid = c := byComputing
theorem bad1 ∀ (c d: Char): c = d := byComputing
theorem bad2 ∀ (c: Char): c = 'a' := byComputing
theorem bad3 ∀ (c: Char): c.code = 97 := byComputing
theorem bad4 ∀ (c: Char): (c == 'a') = True := byComputing
theorem bad5 ∀ (c: Char): (c == 'a') = False := byComputing
theorem bad6 ∀ (c: Char): c.toNat = 0 := byComputing
theorem bad7 ∀ (c: Char): c.isDigit = False := byComputing
theorem bad8 ∀ (c: Char) (h: c.code = 97): c = 'a' := byComputing
theorem bad9 ∀ (c d: Char) (h: c.code = d.code): c = d := byComputing
theorem bad10 ∀ (c: Char): (Text.singleton c).length = 0 := byComputing
theorem bad11 ∀ (c: Char): Text.singleton c = "a" := byComputing
theorem bad12 ∀ (c: Char): (MkText [c] == "a") = False := byComputing
theorem bad13 ∀ (c: Char): (MkText [c] == "a") = True := byComputing
theorem bad14 ∀ (c: Char): (c < 'a') = True := byComputing
theorem bad15 ∀ (c: Char): (c < 'a') = False := byComputing
