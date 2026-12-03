-- `a ⊆ b` (D3930): every member of `a` is a member of `b`. It is the
-- proposition `∀ (x ∈ a) => x ∈ b`, the same term as the long form, and
-- where a `Bool` is expected it is a test. `a ⊇ b` is `b ⊆ a`. The symbols
-- have no ASCII spelling (D3932).
import Std (Bag, Map, Set)

-- A statement. A proof takes a member and the proof that it is one, as
-- for the long form.
theorem subsetSelf ∀ (a: Set Nat): a ⊆ a := x member => member

-- The long form and `⊆` are one proposition, so each proves the other.
theorem fromLong ∀ (a b: Set Nat) (long: ∀ (x ∈ a) => x ∈ b): a ⊆ b := long

theorem toLong ∀ (a b: Set Nat) (sub: a ⊆ b): ∀ (x ∈ a) => x ∈ b := sub

-- A hypothesis is applied to a member; two compose.
theorem subsetTrans ∀ (a b c: Set Nat) (ab: a ⊆ b) (bc: b ⊆ c): a ⊆ c := x member => bc x (ab x member)

-- `⊇` is `⊆` turned round.
theorem superset ∀ (a b: Set Nat) (sub: a ⊆ b): b ⊇ a := sub

-- The two sides needn't be the same kind of collection: a list in a set,
-- a set in a map's keys, a bag in a list.
theorem listInSet ∀ (xs: List Nat) (seen: Set Nat) (sub: xs ⊆ seen) (x: Nat) (member: x ∈ xs): x ∈ seen := sub x member

def KnownKeys (wanted: Set Text) (prices: Map Text Nat): Prop := wanted ⊆ prices

def Stocked (order: Bag Text) (shelf: List Text): Prop := order ⊆ shelf

-- A side may use the name `x` itself.
theorem ownX ∀ (x y: List Nat) (sub: x ⊆ y) (n: Nat) (member: n ∈ x): n ∈ y := sub n member

-- It binds as `∈` and `=` do: tighter than `∧`, looser than `++`.
theorem both ∀ (xs ys zs: List Nat) (left: xs ⊆ zs) (right: ys ⊆ zs): xs ⊆ zs ∧ ys ⊆ zs := Both left right

def Covered (xs ys zs: List Nat): Prop := xs ++ ys ⊆ zs

-- Where a `Bool` is expected it is the test: `a.isSubset b` on two sets.
def allowed: Set Nat := [1, 2, 3].toSet

def permitted (asked: Set Nat): Text := if asked ⊆ allowed then "yes" else "no"

test "⊆ on sets is a test" := permitted [1, 3].toSet == "yes" ∧ permitted [1, 4].toSet == "no"

test "⊇ on sets" := allowed ⊇ [2].toSet ∧ ¬(allowed ⊇ [5].toSet)

-- With a list on the left, or a set against another kind, it tests each
-- member.
test "⊆ on lists" := [1, 2] ⊆ [3, 2, 1] ∧ ¬([1, 4] ⊆ [3, 2, 1])

test "a list in a set, a set in a list" := [3, 1] ⊆ allowed ∧ allowed ⊆ [1, 2, 3, 4] ∧ ¬([0] ⊆ allowed)

test "⊆ in a filter" := [[1], [4], [2, 3]].filter (asked => asked ⊆ allowed) == [[1], [2, 3]]

-- `if h: a ⊆ b` names the proof, decided by `Set.decSubset` or
-- `List.decSubset`.
def firstAllowed (asked: Set Nat) (x: Nat) (member: x ∈ asked): Bool :=
  if sub: asked ⊆ allowed then
    let known: x ∈ allowed := sub x member
    True
  else False

def listed (xs ys: List Nat): Nat := if sub: xs ⊆ ys then 1 else 0

test "if h: a ⊆ b" := firstAllowed [1].toSet 1 byComputing ∧ listed [1] [1, 2] == 1 ∧ listed [3] [1, 2] == 0

-- An operator section.
test "a section" := [[1], [4]].filter (⊆ allowed) == [[1]]
