# L-MATCH-SOME: A lambda that is `match some`

A warning: a lambda that only matches on its parameters, whose results are `Some e` or `None`, is `match some | p => e`, the `Some`s and the `None` arms dropped (the last arm of a `match some` is `_ => None`). The same goes for a definition's own arms of that shape (`| p => Some e` arms and a last `_ => None`), where `lint --fix=match-some` writes the clause form: the same term, so no hash moves. A definition that only matches an `Option`'s own constructors is `L-OPTION-MAP`'s, unless it ends in `_ => None`. A lambda that is a definition's whole body (`def f: A → Option B := x => match x with …`) is left alone: the clause form would restate its equations.

It also fires on any `match x with` of one scrutinee, wherever it is written but as a definition's whole body, even inside another arm, whose arms all give `Some e` or `None` (some of each, none guarded). The `None` arms may be anywhere and match anything, as long as dropping them sends every value to the `Some` arm it reached before: a `None` arm above a `Some` arm whose patterns it overlaps (`| 1 => None | Succ m => Some m`) keeps the `match`. The fix is `x |> match some | p => e`, a convertible term rather than the same one (the match becomes a function applied to `x`), so `--fix` tries it first and a hash may move. A theorem, an instance and a definition that calls itself in the match are left alone. So is a definition's whole body (or one equation's), and its own arms when a `None` arm is not the last: either rewrite would change the definition's generated equations (`f.eq1`, …), which proofs rewrite with, and an equation is part of the definition's API. A `match` that comes after a statement run for its effects in a block (`skip 2` above it in a definition that performs abilities) is left alone too: the lifted `x |> match some |` is a different term there, which `--fix`'s trial refuses (SW-6839). Where the clause form is wanted anyway, nest the match in the body.

```sw broken
import Std (List, Nat, Option)

type Scan = | Corrupted (illegal: Nat) | Fine

def illegals (scans: List Scan): List Nat := scans.filterMap (scan =>
  match scan with
    | Corrupted illegal => Some illegal
    | _ => None)
```

```sw fixed
import Std (List, Nat)

type Scan = | Corrupted (illegal: Nat) | Fine

def illegals (scans: List Scan): List Nat := scans.filterMap (match some | Corrupted illegal => illegal)
```

Nested in an arm, with the `None` arm first:

```sw broken
import Std (Nat, Option)

type Direction = | Up | Down

type Position = { row: Nat, column: Nat }

def step (position: Position) (direction: Direction): Option Position :=
  match direction with
    | Up =>
      match position.row with
        | Zero => None
        | Succ above => Some { position | row = above }
    | Down => Some { position | row = position.row + 1 }
```

```sw fixed
import Std (Nat, Option)

type Direction = | Up | Down

type Position = { row: Nat, column: Nat }

def step (position: Position) (direction: Direction): Option Position :=
  match direction with
    | Up =>
      position.row |> match some
        | Succ above => { position | row = above }
    | Down => Some { position | row = position.row + 1 }
```
