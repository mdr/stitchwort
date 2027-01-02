-- `cases` splits `s.free`, which the goal shows only inside `s.line`, and the
-- hypothesis as it stands. Split in the hypothesis alone it left the goal as it
-- was, and went on to take the two dates apart, which is too large (SW-9466).
import Std (Bool, Date, Text)

type Slot = { from: Date, to: Date, free: Bool }

def Slot.line (s: Slot): Text := if s.free then s.from.text ++ s.to.text else s.to.text ++ s.from.text

theorem ofRecord ∀ (s: Slot) (h: s.free): s.line = s.from.text ++ s.to.text := cases
