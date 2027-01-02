-- The rule's left side is in the goal behind two names, `pieces (joined texts)`.
-- `rewrite` sees through them for simple `texts` and not for `table`'s.
import Std (List, Nat, Text)

def pieces (text: Text): List Text := text.splitList '\n'
def joined (texts: List Text): Text := Text.join texts '\n'

type Best = { kept: Nat, items: List Text }

def table (old new: List Text): Best := match old, new with
  | [], _ => { kept = 0, items = [] }
  | [x, ..xs], [] => { kept = 0, items = [x, ..(table xs []).items] }
  | [x, ..xs], [_, ..ys] => { kept = 0, items = [x, ..(table xs ys).items] }

def Good (texts: List Text): Prop := texts ≠ [] ∧ (∀ (text ∈ texts) => '\n' ∉ text.toList)

theorem ofAny ∀ (texts: List Text) (good: Good texts): (pieces (joined texts)).length = texts.length :=
  rewrite Text.splitListJoin texts '\n' good.left good.right

theorem ofTable ∀ (old: Text) (new: List Text)
    (good: Good ((table (pieces old) new).items.map .trimEnd)):
    (pieces (joined ((table (pieces old) new).items.map .trimEnd))).length
      = ((table (pieces old) new).items.map .trimEnd).length :=
  rewrite Text.splitListJoin ((table (pieces old) new).items.map .trimEnd) '\n' good.left good.right

theorem ofTableByLemma ∀ (old: Text) (new: List Text)
    (good: Good ((table (pieces old) new).items.map .trimEnd)):
    (pieces (joined ((table (pieces old) new).items.map .trimEnd))).length
      = ((table (pieces old) new).items.map .trimEnd).length :=
  ofAny _ good

theorem ofTableVariable ∀ (old new: List Text)
    (good: Good ((table old new).items.map .trimEnd)):
    (pieces (joined ((table old new).items.map .trimEnd))).length = ((table old new).items.map .trimEnd).length :=
  rewrite Text.splitListJoin ((table old new).items.map .trimEnd) '\n' good.left good.right
