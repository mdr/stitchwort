-- A named `match` over a proof of `∨` splits the proof, and each arm proves
-- the goal from its side. A proof is never expected in the goal, so this
-- doesn't warn that the expression wasn't found.
import Std (Bool, Or)

-- A call returning the proof: the hypothesis itself is a variable, and a
-- `match` on a variable never warns.
def eitherProof (b: Bool) (either: b = True ∨ b = False): b = True ∨ b = False := either

theorem same ∀ (b: Bool) (either: b = True ∨ b = False): b = b := match h: eitherProof b either with
  | Inl l => l.trans l.flipped
  | Inr r => r.trans r.flipped
