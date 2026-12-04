--| `valueAt` reads the values `assign` finds as a function on the
--| positions: mapping it over the (distinct) keys gives the values back, it
--| relates each key to its value as the lists are related, its values are
--| in the list, and it is injective on the keys when the values are
--| distinct.

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bool, DecEq, Eq, List, Nat, Void)

--| A member that is not the head is in the rest.
theorem memRestOfNe ∀ [auto eq: DecEq k] (key first: k) (rest: List k)
    (member: key ∈ [first, ..rest])
    (other: key ≠ first):
    key ∈ rest :=
  match member with
    | Inl equal => (other equal.flipped).impossible
    | Inr later => later

--| The first key reads the first value.
theorem valueAtHere ∀ [auto eq: DecEq k] (fallback: v) (first: k) (rest: List k) (value: v) (values: List v):
    valueAt fallback [first, ..rest] [value, ..values] first = value :=
  match DecEq.decide first first with
    | { holds = True, sound = _, complete = _ } => byComputing
    | { holds = False, sound = _, complete = refl } => Void.impossible (Bool.falseNotTrue (refl byComputing))

--| A key other than the first reads from the rest.
theorem valueAtLater ∀ [auto eq: DecEq k] (fallback: v) (first: k) (rest: List k) (value: v) (values: List v) (key: k)
    (other: key ≠ first):
    valueAt fallback [first, ..rest] [value, ..values] key = valueAt fallback rest values key :=
  match DecEq.decide first key with
    | { holds = True, sound = same, complete = _ } => (other (same byComputing).flipped).impossible
    | { holds = False, sound = _, complete = _ } => byComputing

--| Reading each of distinct keys gives the values, in order.
theorem mapValueAt ∀ [auto eq: DecEq k] (fallback: v) (keys: List k) (values: List v)
    (lengths: keys.length = values.length) (h: keys.Distinct):
    keys.map (valueAt fallback keys values) = values :=
  match keys, values, h with
    | [], [], distinct => byComputing
    | [first, ..rest], [value, ..values], Both fresh distinct =>
      rewrite valueAtHere fallback first rest value values,
          List.mapCongMem rest
            (valueAt fallback [first, ..rest] [value, ..values])
            (valueAt fallback rest values)
            (key member =>
              valueAtLater fallback first rest value values key (same => fresh (rewrite <- same then member))),
          mapValueAt fallback rest values (Nat.succInjective lengths) distinct

--| A key's value is related to it as the values are to the keys.
theorem valueAtRelated ∀ [auto eq: DecEq k] (fallback: v) (related: v → k → Prop):
    ∀ (keys: List k) (values: List v) => List.All2 related values keys
      → ∀ (key ∈ keys) => related (valueAt fallback keys values key) key
  | [first, ..rest], [value, ..values], Both here later, key, member =>
    match DecEq.decide first key with
      | { holds = True, sound = same, complete = _ } => rewrite (same byComputing).flipped then here
      | { holds = False, sound = _, complete = missed } =>
        valueAtRelated fallback related rest values later key
          (memRestOfNe key first rest member (same => Bool.falseNotTrue (missed same.flipped)))
  | [], values, related2, key, member => member.impossible
  | [first, ..rest], [], related2, key, member => related2.impossible

--| A key's value is one of the values.
theorem valueAtMember ∀ [auto eq: DecEq k] (fallback: v):
    ∀ (keys: List k) (values: List v) => keys.length = values.length
      → ∀ (key ∈ keys) => valueAt fallback keys values key ∈ values
  | [], values, lengths, key, member => member.impossible
  | [first, ..rest], [], lengths, key, member => (Nat.succNotZero _ lengths).impossible
  | [first, ..rest], [value, ..values], lengths, key, member =>
    match DecEq.decide first key with
      | { holds = True, sound = _, complete = _ } => Inl byComputing
      | { holds = False, sound = _, complete = missed } =>
        Inr
          (valueAtMember fallback rest values
            (Nat.succInjective lengths)
            key
            (memRestOfNe key first rest member (same => Bool.falseNotTrue (missed same.flipped))))

--| Distinct values mean distinct keys have distinct values.
theorem valueAtInjective ∀ [auto eq: DecEq k] (fallback: v):
    ∀ (keys: List k) (values: List v) => keys.length = values.length
      → values.Distinct
      → ∀ (first second: k) => first ∈ keys
        → second ∈ keys
        → valueAt fallback keys values first = valueAt fallback keys values second
        → first = second
  | [], values, lengths, distinct, first, second, inFirst, inSecond, same => inFirst.impossible
  | [head, ..rest], [], lengths, distinct, first, second, inFirst, inSecond, same =>
    Void.impossible (Nat.succNotZero _ lengths)
  | [head, ..rest], [value, ..values], lengths, Both fresh distinct, first, second, inFirst, inSecond, same =>
    match DecEq.decide head first with
      | { holds = True, sound = firstHere, complete = _ } =>
        match DecEq.decide head second with
          | { holds = True, sound = secondHere, complete = _ } =>
            Eq.trans (firstHere byComputing).flipped (secondHere byComputing)
          | { holds = False, sound = _, complete = secondMissed } =>
            Void.impossible
              (fresh
                (rewrite same then
                  valueAtMember fallback rest values
                    (Nat.succInjective lengths)
                    second
                    (memRestOfNe second head rest inSecond (same => Bool.falseNotTrue (secondMissed same.flipped)))))
      | { holds = False, sound = _, complete = firstMissed } =>
        match DecEq.decide head second with
          | { holds = True, sound = _, complete = _ } =>
            Void.impossible
              (fresh
                (rewrite <- same then
                  valueAtMember fallback rest values
                    (Nat.succInjective lengths)
                    first
                    (memRestOfNe first head rest inFirst (same => Bool.falseNotTrue (firstMissed same.flipped)))))
          | { holds = False, sound = _, complete = secondMissed } =>
            valueAtInjective fallback rest values
              (Nat.succInjective lengths)
              distinct
              first
              second
              (memRestOfNe first head rest inFirst (same => Bool.falseNotTrue (firstMissed same.flipped)))
              (memRestOfNe second head rest inSecond (same => Bool.falseNotTrue (secondMissed same.flipped)))
              same
