-- `False` and `True` as `Bool` values are fine: a side of an `=`, a `Bool`
-- definition's body or result, and a test. The lint `bool-false-prop` is
-- quiet there, and where the proposition is written `Void` or `Unit`.
import Std (List, Nat)

def isOff (b: Bool): Bool := b = False

theorem offIsFalse ∀ (b: Bool) (h: b = False): b = False := h

def invert (a b: Bool): Bool := if a then False else b

def never (a: Bool): Bool := a && False

test "off" := isOff False

theorem noNegative ∀ (n: Nat) (h: n < 0): Void := arithmetic

theorem skipVoid ∀ (p: Prop): p → Void → p := h _ => h

theorem splitUnit ∀ (n: Nat) (both: n ≥ 0 ∧ Unit): n ≥ 0 := both.left

-- Where the `Bool` is meant as a proposition, `@[allow]` says so.
@[allow "bool-false-prop"]
theorem boolMeant ∀ (n: Nat) (h: n < 0): False := arithmetic

-- A `Prop`-valued definition's `True` and `False` arms are an idiom its
-- proofs compute through, so they stay quiet.
def AllSmall: List Nat → Prop
  | [] => True
  | [x, ..rest] => x < 10 ∧ AllSmall rest

def NoneSmall: List Nat → Prop
  | [] => True
  | [x, ..rest] => False
