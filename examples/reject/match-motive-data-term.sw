-- expect-error: E-MATCH-MOTIVE
-- Data written in the goal whose type mentions the scrutinee: generalising
-- `List.length [1, 1]` (which is 2) leaves `Two`, a `Tagged 2`, where `two`
-- would want a `Tagged s`. A proof there would be taken out as a variable
-- (accept/match-motive-proof-term.sw); data never is, since what the arms
-- prove would no longer be about it, so the message names it.

import Std (List)

type Tagged: Nat → Type = | Two: Tagged 2

def two (m: Nat) (t: Tagged m): Bool → Nat
  | True => m
  | False => 2

theorem twoIsTwo ∀ (b: Bool): two (List.length [1, 1]) Two b = 2 := match List.length [1, 1] with
  | Zero => byComputing
  | Succ _ => byComputing
