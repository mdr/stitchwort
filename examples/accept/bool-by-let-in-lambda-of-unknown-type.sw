-- A `Bool` dot call is read as a proposition also where it comes by way of a
-- `let`, or is the `then` of an `if`, in a lambda whose parameter's type only a
-- later argument says: the same as where the type is written (SW-9450).
import Std (List, Char, Nat, Bool)

type Seat = { taken: Bool, rank: Nat, ok: Prop }

theorem branches ∀ (b: Bool) (cs: List Char)
    (h: List.All ((c: Char) => if b then c.isWhitespace else c.isAsciiUppercase) cs):
    List.All (c => if b then c.isWhitespace else c.isAsciiUppercase) cs :=
  h

theorem negated ∀ (cs: List Char)
    (h: List.All ((c: Char) => let blank := c.isWhitespace; ¬blank) cs):
    List.All (c => let blank := c.isWhitespace; ¬blank) cs :=
  h

theorem named ∀ (cs: List Char)
    (h: List.All ((c: Char) => let blank := c.isWhitespace; blank) cs):
    List.All (c => let blank := c.isWhitespace; blank) cs :=
  h

theorem joined ∀ (xs: List Seat)
    (h: List.All ((s: Seat) => let taken := s.taken; taken ∧ s.rank = 1) xs):
    List.All (s => let taken := s.taken; taken ∧ s.rank = 1) xs :=
  h

theorem lastLine ∀ (xs: List Seat)
    (h: List.All ((s: Seat) => let first := 1; s.taken) xs):
    List.All (s => let first := 1; s.taken) xs :=
  h

-- What is a proposition stays itself.
theorem ofProps ∀ (b: Bool) (xs: List Seat)
    (h: List.All ((s: Seat) => if b then s.ok else s.rank = 1) xs):
    List.All (s => if b then s.ok else s.rank = 1) xs :=
  h

theorem propNamed ∀ (xs: List Seat)
    (h: List.All ((s: Seat) => let ok := s.ok; ok ∧ s.rank = 1) xs):
    List.All (s => let ok := s.ok; ok ∧ s.rank = 1) xs :=
  h
