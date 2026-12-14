-- effectful-let-facts.md (c3): in an arm of an unnamed `match e with`, and
-- in the lines below `let p := e else x`, an `[auto]` argument may be
-- proved by the equation `e = p`, as by a named `match`'s. The equation is
-- bound only where such an argument needs it; elsewhere the term is the
-- one an unnamed `match` always made.
import Std (Fail, List, Option)

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }

def headed (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Headed :=
  { items = xs, first = first, isHead = isHead }

-- In the arm.
def viaMatch (xs: List Nat): {Fail} Headed := match xs.head with
  | None => Fail.fail "empty"
  | Some first => headed xs first

-- Below `let … else`: the rest of the block is the arm.
def viaLetElse (xs: List Nat): {Fail} Headed :=
  let Some first := xs.head else Fail.fail "empty"
  headed xs first

-- Pure, with a default in the `else`.
def firstOr (xs: List Nat) (default: Nat): Nat :=
  let Some first := xs.head else default
  (headed xs first).first

-- An `[auto]` argument the arm proves without the equation leaves the
-- `match` as it was.
def safeDiv (n d: Nat) [auto nonzero: d ≠ 0]: Nat := n / d

def halfFirst (xs: List Nat): Nat := match xs.head with
  | None => 0
  | Some first => safeDiv first 2
