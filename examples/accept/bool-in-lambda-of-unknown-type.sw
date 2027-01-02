-- A `Bool` dot call stands for a proposition in a lambda whose parameter's type
-- only a later argument says, as it does where the type is written (SW-9437).
import Std (List, Char, Nat, Bool, Option, Exists)

type Seat = { taken: Bool, rank: Nat, ok: Prop }

theorem bare ∀ (xs: List Seat) (h: List.All ((s: Seat) => s.taken) xs): List.All (s => s.taken) xs := h

theorem negated ∀ (cs: List Char) (h: List.All ((c: Char) => ¬c.isWhitespace) cs): List.All (c => ¬c.isWhitespace) cs :=
  h

theorem joined ∀ (xs: List Seat)
    (h: List.All ((s: Seat) => s.taken ∧ (¬s.taken ∨ s.rank = 1)) xs):
    List.All (s => s.taken ∧ (¬s.taken ∨ s.rank = 1)) xs :=
  h

theorem implied ∀ (xs: List Seat)
    (h: List.All ((s: Seat) => s.taken → s.rank = 1 → s.taken) xs):
    List.All (s => s.taken → s.rank = 1 → s.taken) xs :=
  h

-- A field that is a proposition stays itself.
theorem field ∀ (xs: List Seat) (h: List.All ((s: Seat) => s.ok → s.ok) xs): List.All (s => s.ok → s.ok) xs := h

theorem both ∀ (xs: List Seat)
    (h: List.All ((s: Seat) => s.taken ↔ s.rank = 1) xs):
    List.All (s => s.taken ↔ s.rank = 1) xs :=
  h

theorem some ∀ (xs: List Seat)
    (h: List.All ((s: Seat) => ∃ (n: Nat) => s.taken) xs):
    List.All (s => ∃ (n: Nat) => s.taken) xs :=
  h

theorem clauses ∀ (xs: List (Option Nat))
    (h: List.All ((o: Option Nat) => ¬o.isSome) xs):
    List.All (o => ¬o.isSome) xs :=
  h
