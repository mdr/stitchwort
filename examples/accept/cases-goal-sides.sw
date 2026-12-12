-- A case nothing else closes is closed by its goal's shape
-- (docs/proposals/cases-closing.md §4.1): an `↔` as its two directions,
-- each this same `cases` under its introduced premise, and an `∨` by a side
-- that closes without a split, left first.
type Spot = { row: Nat, column: Nat }

def Spot.edges (s: Spot): Nat := (if s.row == 0 then 1 else 0) + (if s.column == 0 then 1 else 0)

-- What `{ forward = fewer => cases then arithmetic, backward = onBorder =>
-- cases then arithmetic }` proved by hand.
theorem onEdge ∀ (s: Spot): 0 < s.edges ↔ s.row = 0 ∨ s.column = 0 := cases then arithmetic

theorem orFromPart ∀ (p q: Nat → Prop) (n: Nat) (held: p n ∧ q n): q (n + 1) ∨ q n := cases

theorem orFromPartDeeper ∀ (p q: Nat → Prop) (n: Nat) (held: p n ∧ q n): q (n + 1) ∨ q (n + 2) ∨ p n := cases
