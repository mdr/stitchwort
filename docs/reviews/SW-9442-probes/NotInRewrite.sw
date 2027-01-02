--| A fact `x ∈ s` is a rule for `rewrite`; `x ∉ s` isn't.
import Std (Bool, Set, Text)

def pick (s: Set Text) (x: Text): Text := if x ∈ s then x else "none"

theorem inside ∀ (s: Set Text) (x: Text) (there: x ∈ s): pick s x = x := rewrite there then byComputing

theorem outside ∀ (s: Set Text) (x: Text) (absent: x ∉ s): pick s x = "none" := rewrite absent then byComputing

theorem outsideLonger ∀ (s: Set Text) (x: Text) (absent: x ∉ s): pick s x = "none" :=
  rewrite Bool.falseOfNotTrue _ absent then byComputing
