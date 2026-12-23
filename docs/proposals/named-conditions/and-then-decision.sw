import Std (Decidable, Bool)

type AndThen (p: Prop) (q: p → Prop): Prop =
  | BothThen (left: p) (right: q left)

-- Refused today: `q l` and `q (s byComputing)` differ only in a proof, and
-- aren't taken as the same proposition.
-- Its decision, the right side decided only under the left's proof.
def AndThen.decide [p: Prop] [q: p → Prop] (dp: Decidable p)
    (dq: ∀ (l: p) => Decidable (q l)):
    Decidable (AndThen p q) :=
  match dp with
    | { holds = True, sound = s, complete = c } =>
      match dq (s byComputing) with
        | { holds = True, sound = s2, complete = c2 } => Decidable.yes (BothThen (s byComputing) (s2 byComputing))
        | { holds = False, sound = s2, complete = c2 } => Decidable.no ((h: AndThen p q) =>
          match h with
            | BothThen l r => Bool.falseNotTrue (c2 r))
    | { holds = False, sound = s, complete = c } => Decidable.no (h =>
      match h with
        | BothThen l r => Bool.falseNotTrue (c l))
