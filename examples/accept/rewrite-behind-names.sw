-- The rule's left side is in the goal under other names, `pieces` and `joined`,
-- or the goal's is in the rule, and its argument computes part of the way, so the
-- goal as it computes has gone past it (SW-9414).
import Std (List, Nat, Text)

def pieces (text: Text): List Text := text.splitList '\n'

def joined (texts: List Text): Text := Text.join texts '\n'

def count (text: Text): Nat := (pieces text).length

type Best = { kept: Nat, items: List Text }

def table (old new: List Text): Best := match old, new with
  | [], _ => { kept = 0, items = [] }
  | [x, ..xs], [] => { kept = 0, items = [x, ..(table xs []).items] }
  | [x, ..xs], [_, ..ys] => { kept = 0, items = [x, ..(table xs ys).items] }

def Good (texts: List Text): Prop := texts ≠ [] ∧ (∀ (text ∈ texts) => '\n' ∉ text.toList)

theorem underTwoNames ∀ (old: Text) (new: List Text)
    (good: Good ((table (pieces old) new).items.map .trimEnd)):
    (pieces (joined ((table (pieces old) new).items.map .trimEnd))).length
      = ((table (pieces old) new).items.map .trimEnd).length :=
  rewrite Text.splitListJoin ((table (pieces old) new).items.map .trimEnd) '\n' good.left good.right

theorem underThree ∀ (old: Text) (new: List Text)
    (good: Good ((table (pieces old) new).items.map .trimEnd)):
    count (joined ((table (pieces old) new).items.map .trimEnd))
      = ((table (pieces old) new).items.map .trimEnd).length :=
  rewrite Text.splitListJoin ((table (pieces old) new).items.map .trimEnd) '\n' good.left good.right

theorem piecesJoined ∀ (texts: List Text) (good: Good texts): pieces (joined texts) = texts :=
  Text.splitListJoin texts '\n' good.left good.right

-- The rule has the names, and the goal what they stand for.
theorem ruleHasTheNames ∀ (x: Text) (old: List Text)
    (good: Good [x, ..old]):
    ((Text.join [x, ..old] '\n').splitList '\n').length = [x, ..old].length :=
  rewrite piecesJoined [x, ..old] good
