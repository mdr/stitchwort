-- expect-warning: W-MATCH-UNCONFIRMED
-- The name a `match` gives its equation, where the expression matched is too
-- large to compute: the arm's `ran` says `settle x k limit = Some y`, and
-- `goesOn`, a hypothesis about the same expression, has it replaced and asks
-- for `Some y = Some y`. The first is a proof of the second, as it is where
-- the expression is small. It was refused (E-TYPE-MISMATCH), and only
-- `byComputing` would do. (docs/syntax.md, "Generalised `match`"; SW-8622)
import Std (Nat, Option)

-- Each round is an `if` stuck on `x`, so `settle x k 3000` computes to three
-- thousand nested `if`s.
def settle (x k: Nat): (rounds: Nat) → Option Nat
  | Zero => None
  | Succ more =>
    let next := x * k + 1
    if next == x then Some x else settle next k more

def limit: Nat := 3000

theorem settledKeeps ∀ (x k: Nat) (keeps: Option Nat → Prop)
    (never: keeps None) (goesOn: ∀ (y: Nat) => settle x k limit = Some y → keeps (Some y)):
    keeps (settle x k limit) :=
  match ran: settle x k limit with
    | None => never
    | Some y => goesOn y ran
