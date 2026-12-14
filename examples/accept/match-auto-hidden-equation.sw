-- effectful-let-facts.md (c3): in an arm of an unnamed `match e with`, and
-- in the lines below `let p := e else x`, an `[auto]` argument may be
-- proved by the equation `e = p`, as by a named `match`'s. The equation is
-- bound only where such an argument needs it; elsewhere the term is the
-- one an unnamed `match` always made.
import Std (byDecision, Fail, List, Option)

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

-- The same `match` with its equation named: the same term as `viaMatch`.
def viaNamed (xs: List Nat): {Fail} Headed := match h: xs.head with
  | None => Fail.fail "empty"
  | Some first => headed xs first

-- An `[auto]` argument that mentions the scrutinee but is proved without
-- the equation (both sides the same) leaves the `match` unnamed.
def sameHead (xs: List Nat) [auto same: xs.head = xs.head]: Nat := 0

def viaSame (xs: List Nat): Nat := match xs.head with
  | None => 0
  | Some _ => sameHead xs

-- Nested: each level's argument wants that level's equation.
def bothHeads (xs ys: List Nat): {Fail} (Headed, Headed) := match xs.head with
  | None => Fail.fail "no first"
  | Some a =>
    match ys.head with
      | None => Fail.fail "no second"
      | Some b => (headed xs a, headed ys b)

-- Two scrutinees in one `match`.
def pairHeads (xs ys: List Nat): {Fail} (Headed, Headed) := match xs.head, ys.head with
  | Some a, Some b => (headed xs a, headed ys b)
  | _, _ => Fail.fail "empty"

-- A chain of `let … else` lines, each wanting its equation: a check per
-- line, not one per combination of lines.
def fourHeads (ws xs ys zs: List Nat): {Fail} Nat :=
  let Some a := ws.head else Fail.fail "w"
  let Some b := xs.head else Fail.fail "x"
  let Some c := ys.head else Fail.fail "y"
  let Some d := zs.head else Fail.fail "z"
  let Some e := (ws ++ xs).head else Fail.fail "wx"
  (headed ws a).first + (headed xs b).first + (headed ys c).first + (headed zs d).first + (headed (ws ++ xs) e).first

-- In a `decreasing` definition, whose `match`es give their equation to the
-- recursive calls as well.
def headsDown (n: Nat) (xs: List Nat): Nat
    decreasing n
:=
  match n, xs.head with
    | 0, _ => 0
    | Succ m, None => headsDown m xs
    | Succ m, Some first => (headed xs first).first + headsDown m xs

-- `byDecision` is an `[auto]` argument too.
def viaDecision (xs: List Nat): {Fail} Headed :=
  let Some first := xs.head else Fail.fail "empty"
  { items = xs, first = first, isHead = byDecision }
