-- expect-warning: L-MATCH-OR-FAIL
-- A shape inside another's rest still earns its own hint: the outer one's
-- trial of its rewritten form doesn't try the inner ones again, and each
-- inner one is tried when the code is checked as written.
import Std (Fail, List, Option)

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }

def headed (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Headed :=
  { items = xs, first = first, isHead = isHead }

def nested (xs ys: List Nat): {Fail} Nat := match h: xs.head with
  | None => Fail.fail "empty"
  | Some a =>
    match g: ys.head with
      | None => Fail.fail "empty"
      | Some b =>
        match k: (xs ++ ys).head with
          | None => Fail.fail "empty"
          | Some c => (headed xs a).first + b + c
