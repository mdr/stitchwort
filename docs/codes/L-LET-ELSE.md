# L-LET-ELSE: A nested rest after a way out

A hint: a two-arm `match` that is the last line of a block, whose first arm is the rest of the block and whose second is `_ => x`, nests the rest one level deeper for every such `match`. `let p := e else x` followed by the rest is that very `match` written flat, the same term with the same hash, so the rest stays at the block's own indentation.

It fires when the `match` is a definition's body, the last line of a block, or the whole result of an arm; has no guards; its first arm's pattern is one some value doesn't match, and its result is itself a block (a `let`, a sequence of lines) or another `match`; and its second arm is `_ => x` with `x` on one line.

It stays silent where the way out is written as a constructor (`None`, `Err _`) or comes first. Those are another `match`, not the one `let … else` stands for: their hash differs, and so do the definition's generated equations (`f.eq.none` becomes `f.eq.alt2`), which proofs may name. Write `_` for the way out to have the hint (that changes the equations the same way, once). It is also silent where the rest is one line, where the `match` is an argument or a branch of an `if`, and in a theorem.

`lint --fix=let-else` applies the fix. Allow the hint with `@[allow "let-else"]` in a definition that keeps the nesting on purpose.

```sw broken
import Std (Nat, Option)

def total (a: Option Nat) (b: Option Nat): Nat := match a with
  | Some x =>
    let y := x + 1
    match b with
      | Some z => y + z
      | _ => y
  | _ => 0
```

```sw fixed
import Std (Nat, Option)

def total (a: Option Nat) (b: Option Nat): Nat :=
  let Some x := a else 0
  let y := x + 1
  let Some z := b else y
  y + z
```
