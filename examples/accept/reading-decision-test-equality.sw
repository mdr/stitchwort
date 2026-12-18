-- expect-warning: W-DECISION-TEST
-- The same rule for equations: a type whose decision of `a = b` tests
-- with something other than the test its `@[reading]` reads as `a = b`
-- is warned about (docs/proposals/bool-as-proposition.md §13).
import Std (Bool)

type Level = | Low | High

def levelSame (a b: Level): Bool := match a, b with
  | Low, Low => True
  | High, High => True
  | _, _ => False

@[reading]
theorem levelSameReads ∀ (a b: Level): levelSame a b ↔ a = b := {
  forward = h =>
    match a, b with
      | Low, Low => byComputing
      | High, High => byComputing,
  backward = h =>
    J
      (y q => levelSame a y = True)
      (match a with
        | Low => byComputing
        | High => byComputing)
      h
}

-- Equal in what it computes, but not the test the reading is stated for.
def levelOther (a b: Level): Bool := levelSame a b

instance decLevel (a b: Level): Decidable (a = b) := {
  holds = levelOther a b,
  sound = h => (levelSameReads a b).forward h,
  complete = h => (levelSameReads a b).backward h
}
