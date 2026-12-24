-- expect-warning: L-ARITHMETIC-REDUNDANT
-- `arithmetic` reads every hypothesis in scope: a parameter's fact, a `let`'s,
-- an `if`'s condition. Listing one of them as `arithmetic [h]` adds nothing,
-- and the lint `arithmetic-redundant` (a hint) says so where the tactic
-- proves the goal without the item. Its fix drops the items; an emptied list
-- becomes plain `arithmetic`. An `if h:` whose name is only listed is
-- `if-name-unused`'s (`gap`): its fix drops `h` from the list, so this lint
-- leaves that item alone. In a `decreasing` definition whose recursive call
-- needs `h` (`countDown`), `if-name-unused` stays quiet and the listed `h` is
-- this lint's.
import Std (Nat)

theorem fromParameter ∀ (a b: Nat) (ordered: a < b): a ≤ b := arithmetic [ordered]

theorem fromLet ∀ (a b: Nat) (ordered: a < b): a < b + 1 :=
  let step: a + 1 ≤ b := arithmetic
  arithmetic [step, ordered]

theorem keepsTheOthers ∀ (a b c: Nat) (ab: a ≤ b) (bc: b ≤ c): a ≤ c := arithmetic [ab, bc, Nat.zeroLe a]

theorem fromLess ∀ (a b: Nat) (h: a < b): a ≤ b := arithmetic

def namedIf (a b: Nat): Nat :=
  if h: a < b then
    let known: a ≤ b := fromLess a b h
    let below: a < b + 1 := arithmetic [h]
    b - a
  else 0

theorem plainIf ∀ (a b: Nat): a < b ∨ b ≤ a := if a < b then Inl arithmetic else Inr arithmetic

def countDown (n: Nat): Nat
    decreasing n
:=
  if h: 0 < n then
    let below: n - 1 < n := arithmetic [h]
    countDown (n - 1)
  else 0

def gap (a b: Nat): Nat :=
  if h: a < b then
    let below: a < b + 1 := arithmetic [h]
    b - a
  else 0

--| A weight a courier takes.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

-- A record's proof field is read from scope too, so listing it adds nothing.
theorem fromField ∀ (weight: Weight): weight.grams ≤ 30000 := arithmetic [weight.ok]
