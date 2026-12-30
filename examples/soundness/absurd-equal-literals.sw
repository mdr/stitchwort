-- expect-error: E-NOT-EMPTY
-- `()` matches an equation of two literals only where they differ. Equal ones,
-- however written, and one beside a variable that may be it, stay refused
-- (SW-9220). The pairs that differ are in accept/absurd-distinct-literals.sw.
import Std (Char, List, Nat, Option, Text, Void)

theorem sameText: "ab" = "ab" → Void
  | ()

theorem joinedText: "a" ++ "b" = "ab" → Void
  | ()

theorem spelledText: MkText ['a', 'b'] = "ab" → Void
  | ()

theorem sameChar: 'あ' = 'あ' → Void
  | ()

theorem sameNumber: 1000 = 1000 → Void
  | ()

theorem summedNumber: 400 + 600 = 1000 → Void
  | ()

theorem sameList: ["a", "b"] = ["a", "b"] → Void
  | ()

theorem someText ∀ (t: Text): t = "ab" → Void
  | ()

theorem someChar ∀ (c: Char): c = 'あ' → Void
  | ()

theorem someNumber ∀ (n: Nat): Some n = Some 1000 → Void
  | ()

theorem someItem ∀ (t: Text): ["a", t] = ["a", "b"] → Void
  | ()
