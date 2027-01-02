-- expect-warning: W-REWRITE-REPEATEDLY-UNSTATED
-- What `rewrite repeatedly` leaves depends on its rules, so a proof after
-- `then` that relies on its exact form breaks far from the cause when a rule
-- changes. State what is left (`then (t: P)`, a typed `let`), or end with a
-- closer that doesn't depend on the form (`arithmetic`, `cases`). The warning
-- writes what is left out, where it is short (SW-9366).
import Std (List, Nat)

theorem unstated ∀ (xs ys: List Nat) (h: xs = ys): (xs ++ []) ++ [] = ys := rewrite repeatedly [List.appendNil] then h

theorem stated ∀ (xs ys: List Nat) (h: xs = ys): (xs ++ []) ++ [] = ys :=
  rewrite repeatedly [List.appendNil] then (h: xs = ys)

-- A proof of each part, by hypotheses: `cases` finds those.
theorem eachPart ∀ (a b c: List Nat) (one: a.isEmpty) (two: b.isEmpty) (three: c.isEmpty): (a ++ b ++ c).isEmpty :=
  rewrite repeatedly [List.isEmptyAppend] then (one, two, three)

theorem eachPartStated ∀ (a b c: List Nat) (one: a.isEmpty) (two: b.isEmpty) (three: c.isEmpty):
    (a ++ b ++ c).isEmpty :=
  rewrite repeatedly [List.isEmptyAppend] then ((one, two, three): (a.isEmpty && b.isEmpty && c.isEmpty) = True)

theorem eachPartFound ∀ (a b c: List Nat) (one: a.isEmpty) (two: b.isEmpty) (three: c.isEmpty): (a ++ b ++ c).isEmpty :=
  rewrite repeatedly [List.isEmptyAppend] then cases
