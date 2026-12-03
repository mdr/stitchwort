import Std (Text, Char, List, Nat)
theorem ok1 ∀ (t: Text): MkText t.chars = t := byComputing
theorem bad1 ∀ (t: Text): t.length = 0 := byComputing
theorem bad2 ∀ (t: Text): t = "" := byComputing
theorem bad3 ∀ (t: Text): (t == "") = True := byComputing
theorem bad4 ∀ (t: Text): t ++ "a" = "a" := byComputing
theorem bad5 ∀ (t u: Text): t ++ u = u ++ t := byComputing
theorem bad6 ∀ (t: Text): MkText t.chars = "" := byComputing
theorem bad7 ∀ (t: Text): (MkText t.chars).length = 0 := byComputing
theorem bad8 ∀ (t: Text): (MkText ['a', ..t.chars]).length = 1 := byComputing
theorem bad9 ∀ (t: Text): (MkText ['a', ..t.chars] == "a") = True := byComputing
theorem bad10 ∀ (t: Text): (MkText ['a', ..t.chars] == "a") = False := byComputing
theorem bad11 ∀ (t: Text): MkText ['a', ..t.chars] = "a" := byComputing
theorem bad12 ∀ (t: Text): (MkText ['a', ..t.chars]).toUpper = "A" := byComputing
theorem bad13 ∀ (t: Text): ("a" ++ t).length = 1 := byComputing
theorem bad14 ∀ (t: Text): (compare (MkText ['a', ..t.chars]) "a") = (compare "a" "a") := byComputing
