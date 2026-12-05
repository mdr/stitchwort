-- `∪` and `∩` join and meet two sets, `⊆` says every member of one is in
-- the other, and `⊇` is `⊆` turned round. Statements use them too, so a
-- fact about sets reads as it would on paper.
import Std (Eq, List, Set, Text, Union)

def warm: Set Text := ["red", "orange", "yellow"].toSet
def bright: Set Text := ["yellow", "white"].toSet

test "union" := warm ∪ bright == ["orange", "red", "white", "yellow"].toSet
test "intersection" := warm ∩ bright == ["yellow"].toSet
test "subset" := (warm ∩ bright ⊆ warm) ∧ (warm ∪ bright ⊇ bright)

-- Where a `Bool` is wanted, `⊆` is the test `isSubset`.
def allowed (asked: Set Text): Bool := asked ⊆ warm ∪ bright

test "allowed" := allowed ["red", "white"].toSet && !(allowed ["blue"].toSet)

-- A lemma stated with them: the library's `Set.subsetUnionLeft` and
-- `Set.unionSubset` prove it.
theorem unionGrows ∀ (a b c: Set Nat) (ab: a ⊆ b): a ∪ c ⊆ b ∪ c :=
  Set.unionSubset a c (b ∪ c) (Set.subsetTrans a b (b ∪ c) ab (Set.subsetUnionLeft b c)) (Set.subsetUnionRight b c)

-- A type of your own gets `∪` with an instance, which carries the laws the
-- operator promises, proved here from `Set`'s.
type Palette = { colours: Set Text }

def Palette.of (colours: Set Text): Palette := { colours = colours }

instance Palette.instUnion: Union Palette := {
  union = a b => Palette.of (a.colours ∪ b.colours),
  unionAssoc = a b c => Eq.cong Palette.of (Set.unionAssoc a.colours b.colours c.colours),
  unionComm = a b => Eq.cong Palette.of (Set.unionComm a.colours b.colours),
  unionSelf = match | { colours = c } => Eq.cong Palette.of (Set.unionSelf c)
}

test "a palette of both" := (Palette.of warm ∪ Palette.of bright).colours.size == 4
