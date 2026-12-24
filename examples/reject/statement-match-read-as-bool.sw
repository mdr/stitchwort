-- expect-error: E-REFL
-- The first arm, a `∧` of decided equations, is a `Bool`, so the whole
-- `match` is one, and the second arm's `=` is a test. The note says so, and
-- how to state propositions, as `lendStates` does.
namespace Probe

type Library = { loans: List Nat }

def lend (library: Library) (book: Nat): Pair Library (Option Nat) :=
  if book == 0 then (library, Some 0) else ({ library | loans = [book, ..library.loans] }, None)

theorem lendLeaves ∀ (library: Library) (book: Nat):
    match lend library book with
      | (after, None) => after.loans.isEmpty = False ∧ after = { library | loans = [book, ..library.loans] }
      | (after, Some _) => after = library :=
  match book with
    | 0 => byComputing
    | Succ k => byComputing

theorem lendStates ∀ (library: Library) (book: Nat):
    (match lend library book with
      | (after, None) => after.loans.isEmpty = False ∧ after = { library | loans = [book, ..library.loans] }
      | (after, Some _) => after = library: Prop) :=
  match book with
    | 0 => byComputing
    | Succ k => Both byComputing byComputing

theorem oneOrOther ∀ (book: Nat): if book == 0 then book = 0 ∧ book = book else book = book := byComputing
