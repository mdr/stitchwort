-- expect-warning: L-MATCH-OR-FAIL
-- effectful-let-facts.md §6.5: a `match h: o with` with `None => Fail.fail msg`
-- and `Some x => rest`, in either order, whose `h` the rest never writes
-- (an `[auto]` argument finds the equation), is `let x := o.orFail msg`,
-- which gives the lines below it the same fact unnamed: the lint
-- `match-or-fail` (a hint) says so. It stays quiet where the rest writes `h`,
-- as an `[auto]` argument given by name or as a field's value.
import Std (Fail, List, Option)

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }

def headed (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Headed :=
  { items = xs, first = first, isHead = isHead }

def viaNone (xs: List Nat): {Fail} Headed := match h: xs.head with
  | None => Fail.fail "empty"
  | Some first => headed xs first

def viaSome (xs: List Nat): {Fail} Headed := match h: xs.head with
  | Some first => headed xs first
  | None => Fail.fail "empty"

-- Not firing: the rest writes `h`.
def givenByName (xs: List Nat): {Fail} Headed := match h: xs.head with
  | None => Fail.fail "empty"
  | Some first => headed xs first [isHead := h]

def givenAsField (xs: List Nat): {Fail} Headed := match h: xs.head with
  | None => Fail.fail "empty"
  | Some first => { items = xs, first, isHead = h }

-- Not firing: an unnamed scrutinee has no name to drop.
def unnamed (xs: List Nat): {Fail} Headed := match xs.head with
  | None => Fail.fail "empty"
  | Some first => headed xs first

-- Not firing: the failing arm isn't `Fail.fail`.
def plain (xs: List Nat): {Fail} Nat := match h: xs.head with
  | None => 0
  | Some first => first
