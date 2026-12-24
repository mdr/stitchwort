--| The `DecEq` interface, its instances for the core types, and
--| the uniqueness of equality proofs it gives.
-- Loaded with the core: `==`, `!=`, `if h: x = y` and `auto` deciding an
-- equation all use `DecEq` instances, found by full key
-- (docs/proposals/prelude-slim.md §2.1).

-- Decidable equality (docs/proposals/interfaces.md §6.1): `a == b`,
-- `a != b`, `if h: a = b` and `auto` deciding an equation all use the
-- `DecEq` instance for the type. A data type or record declared in a
-- program gets one derived, when it can (`T.%instDecEq`).

--| Types whose values can be compared for equality, with a proof: what `==`,
--| `!=` and `if h: a = b` use.
interface DecEq (a: Type) = { decide: (x: a) → (y: a) → Decidable (x = y) }

instance Nat.instDecEq: DecEq Nat := { decide = Nat.decEq }

instance Int.instDecEq: DecEq Int := { decide = Int.decEq }

instance Bool.instDecEq: DecEq Bool := { decide = Bool.decEq }

instance Char.instDecEq: DecEq Char := { decide = Char.decEq }

instance Text.instDecEq: DecEq Text := { decide = Text.decEq }

instance Ordering.instDecEq: DecEq Ordering := { decide = Ordering.decEq }

--| `()` has one value, so any two are equal.
def Builtin.UnitType.decEq: (x: Builtin.UnitType) → (y: Builtin.UnitType) → Decidable (x = y)
  | Builtin.UnitType.UnitValue, Builtin.UnitType.UnitValue => Decidable.yes byComputing

instance Builtin.UnitType.instDecEq: DecEq Builtin.UnitType := { decide = Builtin.UnitType.decEq }

instance List.instDecEq [auto decEq: DecEq a]: DecEq (List a) := { decide = List.decEq (x y => DecEq.decide x y) }

instance Pair.instDecEq [auto decEqA: DecEq a] [auto decEqB: DecEq b]: DecEq (Pair a b) :=
  { decide = Pair.decEq (x y => DecEq.decide x y) (x y => DecEq.decide x y) }

instance Option.instDecEq [auto decEq: DecEq a]: DecEq (Option a) := { decide = Option.decEq (x y => DecEq.decide x y) }

instance Result.instDecEq [auto decEqA: DecEq a] [auto decEqE: DecEq e]: DecEq (Result a e) :=
  { decide = Result.decEq (x y => DecEq.decide x y) (x y => DecEq.decide x y) }

--| Compares values of `a` by a key, given that the key tells values apart:
--| `==` for a type whose values are told apart by one thing they hold or
--| compute, in a line. An abstract type's home writes
--| `instance Voter.instDecEq: DecEq Voter := DecEq.byKey (.value) Voter.ext`.
--| The test is the key's own, so `x == y` computes to `key x == key y`.
--| [`Ord.byKey`] is its partner for the order, and takes the same proof.
def DecEq.byKey [auto decEq: DecEq b] (key: a → b) (inj: ∀ (x y: a) => key x = key y → x = y): DecEq a := {
  decide = x y =>
    {
      holds = (decEq.decide (key x) (key y)).holds,
      sound = h => inj x y ((decEq.decide (key x) (key y)).sound h),
      complete = e => (decEq.decide (key x) (key y)).complete (Eq.cong key e)
    }
}

--| Proofs of an equation in a type with decidable equality are unique
--| ([`Decidable.uniqueEq`], a case of [`Prop.irrel`]).
theorem DecEq.uniqueEq ∀ [auto decEq: DecEq a] [x y: a] (p q: x = y): p = q := Prop.irrel (x = y) p q

--| A test of `x = y` takes the `then` branch when `x = y`: what an arm with a
--| repeated pattern name computes to, once a proof says its two parts are
--| equal. A proof rewrites with it, `rewrite DecEq.ifEq same yes no then …`,
--| where it would otherwise match on the decision.
theorem DecEq.ifEq ∀ [auto eq: DecEq a] [b: Type] [x y: a]
    (same: x = y) (yes no: b):
    (if x = y then yes else no) = yes :=
  match DecEq.decide x y with
    | { holds = True, sound = _, complete = _ } => byComputing
    | { holds = False, sound = _, complete = missed } => Void.impossible (Bool.falseNotTrue (missed same))

--| A test of `x = y` takes the `else` branch when `x ≠ y`: [`DecEq.ifEq`]'s
--| partner, for the general arm after a repeat arm.
theorem DecEq.ifNe ∀ [auto eq: DecEq a] [b: Type] [x y: a]
    (apart: x ≠ y) (yes no: b):
    (if x = y then yes else no) = no :=
  match DecEq.decide x y with
    | { holds = True, sound = same, complete = _ } => Void.impossible (apart (same byComputing))
    | { holds = False, sound = _, complete = _ } => byComputing

--| A test of `x = x` takes the `then` branch: what a repeated pattern name's
--| arm computes to when both parts are the same value, so a proof about it
--| rewrites with this (`rewrite DecEq.reflDecide p then …`) instead of
--| matching on the decision.
theorem DecEq.reflDecide ∀ [auto eq: DecEq a] [b: Type] (x: a) (yes no: b): (if x = x then yes else no) = yes :=
  DecEq.ifEq byComputing yes no

--| Two values are equal or different, as a proof to `match` on: with
--| [`DecEq.ifEq`] and [`DecEq.ifNe`], it splits the cases of a repeat arm and
--| the arm after it, giving the equation or its refutation as a value.
theorem DecEq.split ∀ [auto eq: DecEq a] (x y: a): x = y ∨ x ≠ y := match DecEq.decide x y with
  | { holds = True, sound = same, complete = _ } => Inl (same byComputing)
  | { holds = False, sound = _, complete = missed } => Inr (same => Bool.falseNotTrue (missed same))

--| A derived `==` on values of different constructors tests their tags
--| first: when `Nat.equal i j && f` holds, the tags `i` and `j` are equal.
theorem DecEq.tagsSame ∀ (i j: Nat) [f: Bool] (h: (Nat.equal i j && f) = True): i = j := match t: Nat.equal i j with
  | True => Nat.equalSound i j t
