-- `a ∪ b` and `a ∩ b` (D3931): a union and an intersection, through the
-- lawful interfaces `Union` and `Intersect`. On sets they are
-- `Set.union a b` and `Set.intersect a b`, the same terms as the calls, so
-- every lemma about those applies. The symbols have no ASCII spelling
-- (D3932): the ASCII way is the function, `a.union b`.
import Std (Eq, Set, Union)

def evens: Set Nat := [0, 2, 4, 6].toSet

def small: Set Nat := [0, 1, 2, 3].toSet

test "union and intersection" := evens ∪ small == [0, 1, 2, 3, 4, 6].toSet ∧ evens ∩ small == [0, 2].toSet

-- The same terms as the calls (`hash_stability::union_hashes_as_the_call`).
theorem sameUnion ∀ (a b: Set Nat): a ∪ b = Set.union a b := byComputing

theorem sameIntersect ∀ (a b: Set Nat): a ∩ b = a.intersect b := byComputing

-- `∩` binds tighter than `∪`, and both tighter than `∈`, `⊆` and `=` and
-- looser than `+`.
theorem grouping ∀ (a b c: Set Nat): a ∪ b ∩ c = a ∪ (b ∩ c) := byComputing

theorem leftGroups ∀ (a b c: Set Nat): a ∪ b ∪ c = (a ∪ b) ∪ c := byComputing

theorem inUnion ∀ (a b: Set Nat) (x: Nat) (member: x ∈ a): x ∈ a ∪ b :=
  (Set.containsUnionIff a x b).backward (Inl member)

theorem grows ∀ (a b: Set Nat): a ⊆ a ∪ b := x member => (Set.containsUnionIff a x b).backward (Inl member)

theorem inBoth ∀ (a b: Set Nat) (x: Nat) (member: x ∈ a ∩ b): x ∈ a ∧ x ∈ b :=
  (Set.containsIntersectIff a x b).forward member

test "operands may be calls" := evens.insert 9 ∪ small.remove 0 == [0, 1, 2, 3, 4, 6, 9].toSet

-- The interfaces' laws hold for every instance.
theorem swapped ∀ [auto u: Union s] (a b: s): a ∪ b = b ∪ a := Union.unionComm a b

theorem setsSwap ∀ (a b: Set Nat): a ∪ b = b ∪ a := swapped a b

-- Operator sections.
test "(∪) in a fold" := [evens, small, [9].toSet].foldLeft Set.empty (∪) == [0, 1, 2, 3, 4, 6, 9].toSet

test "(∪ extra) and (∩ small)" :=
  [evens, small].map (∪ [9].toSet) == [[0, 2, 4, 6, 9].toSet, [0, 1, 2, 3, 9].toSet]
    ∧ [evens, [5].toSet].map (∩ small) == [[0, 2].toSet, Set.empty]

-- A type of your own gets `∪` with an instance, its laws proved from
-- `Set`'s.
type Tags = { names: Set Text }

def Tags.union (a b: Tags): Tags := { names = a.names ∪ b.names }

def Tags.of (names: Set Text): Tags := { names = names }

instance Tags.instUnion: Union Tags := {
  union = Tags.union,
  unionAssoc = a b c => Eq.cong Tags.of (Set.unionAssoc a.names b.names c.names),
  unionComm = a b => Eq.cong Tags.of (Set.unionComm a.names b.names),
  unionSelf = match | { names = n } => Eq.cong Tags.of (Set.unionSelf n)
}

def red: Tags := Tags.of ["red", "warm"].toSet

def blue: Tags := Tags.of ["blue", "cold"].toSet

test "a type of your own" := (red ∪ blue).names == ["blue", "cold", "red", "warm"].toSet
