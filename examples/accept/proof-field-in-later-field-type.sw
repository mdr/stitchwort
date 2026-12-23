-- A constructor's proof field named in a later field's type, `right: q left`:
-- in a `match` arm the later field's type mentions the arm's own variable for
-- the proof, which is the same proposition's proof as any other (rule I,
-- SW-7702).
import Std (Bool, Decidable)

type AndThen (p: Prop) (q: p → Prop): Prop =
  | BothThen (left: p) (right: q left)

theorem AndThen.rightAt ∀ [p: Prop] [q: p → Prop] (h: AndThen p q) (at: p): q at := match h with | BothThen l r => r

--| Its decision, the right side decided only under the left's proof.
def AndThen.decide [p: Prop] [q: p → Prop] (dp: Decidable p)
    (dq: ∀ (l: p) => Decidable (q l)):
    Decidable (AndThen p q) :=
  match dp with
    | { holds = True, sound = s, complete = c } =>
      match dq (s byComputing) with
        | { holds = True, sound = s2, complete = c2 } => Decidable.yes (BothThen (s byComputing) (s2 byComputing))
        | { holds = False, sound = s2, complete = c2 } => Decidable.no (match
          | BothThen l r => Bool.falseNotTrue (c2 r))
    | { holds = False, sound = s, complete = c } => Decidable.no (match
      | BothThen l r => Bool.falseNotTrue (c l))

theorem value ∀ (xs: List Nat) (i x: Nat)
    (h: AndThen (i < xs.length) (inRange => xs.getLt i = x)):
    xs.getLt i [ok := h.left] = x :=
  match h with | BothThen l r => r
