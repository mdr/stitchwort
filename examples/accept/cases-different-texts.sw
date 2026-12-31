-- `cases` closes a case with a hypothesis that equates two different texts, as it
-- does one of different constructors, before it splits what another hypothesis is
-- stuck on: here that would be forty answers of `ask`, more than it may split
-- (SW-8178).
import Std (Bool, List, Nat, Option, Result, Text)

--| Looks at the first answers of `ask`, whichever way each goes.
def asked (ask: Nat → Bool): Nat → Option Nat
  | 0 => Some 0
  | Succ n =>
    match ask n with
      | True => (asked ask n).map Succ
      | False => asked ask n

theorem texts ∀ (ask: Nat → Bool) (k: Nat)
    (found: asked ask 40 = Some k)
    (said: Ok "it was finished before" = (Ok "finished": Result Text Text)):
    k = 41 :=
  cases

theorem lists ∀ (ask: Nat → Bool) (k: Nat) (found: asked ask 40 = Some k) (said: ["a", "b"] = ["a", "c"]): k = 41 :=
  cases

--| Two texts that are the same say nothing, and one that isn't known is no literal.
theorem sameText ∀ (name: Text) (said: "a" = "a") (named: name = "b"): Some name = Some "b" := cases
