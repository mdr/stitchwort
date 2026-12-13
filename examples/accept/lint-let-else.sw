-- expect-warning: L-LET-ELSE
-- A two-arm `match` that is a block's last line, with a pattern first whose
-- result is itself a block or another `match` (the rest) and `_ => x` second,
-- is `let p := e else x` with the rest one level out. The lint `let-else` (a
-- hint) says so for each `fires…` below, and the `fixed…` definitions are
-- what its fix writes: the same term, so each pair has one hash in this
-- file's hash snapshot (hash_stability). The `quiet…` ones are left alone.
import Std (Nat, Option, Result)

-- A definition's whole body, and a nested ladder in its last arm.
def firesBody (o p: Option Nat): Nat := match o with
  | Some a =>
    let b := a + 1
    match p with
      | Some c =>
        let d := b + c
        d * 2
      | _ => b
  | _ => 0

def fixedBody (o p: Option Nat): Nat :=
  let Some a := o else 0
  let b := a + 1
  let Some c := p else b
  let d := b + c
  d * 2

-- After a `let`.
def firesAfterLet (xs: List Nat) (r: Result Nat Text): Nat :=
  let base := 10
  match xs with
    | [x, ..rest] =>
      let b := x + base
      match r with
        | Ok c =>
          let d := b + c
          d + rest.length
        | _ => b
    | _ => base

def fixedAfterLet (xs: List Nat) (r: Result Nat Text): Nat :=
  let base := 10
  let [x, ..rest] := xs else base
  let b := x + base
  let Ok c := r else b
  let d := b + c
  d + rest.length

-- An arm's whole result.
def firesInArm (n: Nat) (o: Option Nat): Nat := match n with
  | 0 => 0
  | _ =>
    match o with
      | Some a =>
        let b := a + n
        b * b
      | _ => n

-- The rest is one line: nothing to flatten.
def quietShort (o: Option Nat): Nat := match o with
  | Some a => a + 1
  | _ => 0

-- The way out is `None`, not `_`: `let … else` is the `_` match, a different
-- term, and the definition's equations (`quietNone.eq.none`) would change.
def quietNone (o: Option Nat): Nat := match o with
  | Some a =>
    let b := a + 1
    b * 2
  | None => 0

-- The way out comes first.
def quietFirst (o: Option Nat): Nat := match o with
  | None => 0
  | Some a =>
    let b := a + 1
    b * 2

-- A guard.
def quietGuard (o: Option Nat): Nat := match o with
  | Some a if a > 3 =>
    let b := a + 1
    b * 2
  | _ => 0

-- Three arms.
def quietThree (n: Nat): Nat := match n with
  | 0 => 0
  | 1 => 1
  | m =>
    let k := m + 1
    k * 2

-- Not a block's last line: an argument.
def quietArgument (o: Option Nat): Nat :=
  Succ
    (match o with
      | Some a =>
        let b := a + 1
        b * 2
      | _ => 0)

-- The way out uses the name its pattern binds, which `else` can't.
def quietBinds (r: Result Nat Nat): Nat := match r with
  | Ok a =>
    let b := a + 1
    b * 2
  | Err e => e + 1
