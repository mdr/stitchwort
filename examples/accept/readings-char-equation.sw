-- `==` on `Char` reads as `=`, not as the equation of the codes it
-- computes to: with `.read`, through a `match` on the test, and in
-- `byFacts`, also where the test is a side of a `&&` the fact is a part of
-- (docs/proposals/bool-as-proposition.md §5.4, §9).
import Std (Bool, Char, Nat)

theorem chars ∀ (a b: Char) (h: (a == b) = True): a = b := h.read

theorem charsApart ∀ (a b: Char) (h: (a == b) = False): a ≠ b := h.read

theorem charsByFacts ∀ (a b: Char) (h: (a == b) = True): a = b := byFacts

theorem throughMatch ∀ (a b: Char) (named: a = 'x'): (a == b) = True → b = 'x' := tested =>
  match same: a == b with | True => rewrite <- same.read then named

type Polarity = | Lower | Upper

type Unit = { kind: Char, polarity: Polarity }

def Unit.reactsWith (unit other: Unit): Bool := unit.kind == other.kind && unit.polarity != other.polarity

def Reacts (unit other: Unit): Prop := unit.kind = other.kind ∧ unit.polarity ≠ other.polarity

theorem reactsRead ∀ (unit other: Unit) (h: unit.reactsWith other): Reacts unit other :=
  let (same, opposite) := h
  (same.read, opposite.read.read)

-- The parts of `h` are `byFacts`'s facts too, each read as what its test
-- decides: `unit.kind = other.kind`, not `unit.kind.code = other.kind.code`.
theorem reactsByFacts ∀ (unit other: Unit) (h: unit.reactsWith other): Reacts unit other := byFacts

theorem sameKindByFacts ∀ (unit other: Unit) (h: unit.reactsWith other): unit.kind = other.kind := byFacts
