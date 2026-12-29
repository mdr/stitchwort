-- expect-warning: W-CTOR-HIDES
-- A file with its own `Left` and `Right` that also uses `Either`: its own
-- constructors win the short names, and `Either.Left` names std's (D3615).
import Std (Either)

type Turn = | Left (distance: Nat) | Right (distance: Nat)

def split (turns: List Turn): Pair (List Nat) (List Nat) :=
  turns.partitionMap (match
    | Left d => Either.Left d
    | Right d => Either.Right d)

test "own constructors beside Either's" :=
  split [Left 1, Right 2, Left 3] == MkPair [1, 3] [2]
    ∧ (Either.Left 1: Either Nat Nat) != Either.Right 1
    ∧ (Left 1: Turn) != Right 1
