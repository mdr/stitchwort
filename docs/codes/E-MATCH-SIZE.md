# E-MATCH-SIZE: A `match` too large to compile

Pattern matching has size limits: a number pattern on a `Fin` may be at most 256, because each case refines the type one `FSucc` at a time, and conditions on guarded arms may copy the arms below them only so many times. Compare the value with a condition, or move some guarded arms into a helper.

```sw broken
import Std (Fin)

def name (index: Fin 300): Text :=
  match index with
    | 257 => "big"
    | _ => "small"
```

```sw fixed
import Std (Fin)

def name (index: Fin 300): Text :=
  if index.toNat == 257 then "big" else "small"
```
