# L-MATCHES: A lambda that is `matches |`

A warning: a lambda that only matches on its parameters and whose last alternative is `_ => False` is `matches | p => c`, with the arms that return `True` written without `=> True`. `lint --fix=matches` writes it, which is the same term, so no hash moves.  It leaves a definition whose whole body is one `match`, or a lambda that only matches, alone, as `L-MATCH-SOME` does: lifting it into `x |> matches |` changes the definition's equations, which proofs unfold. A definition written as arms (`| p => c | _ => False`) and a lambda written elsewhere (an argument, say) are still reported (SW-6839, SW-6813).

```sw broken
import Std (List, Nat, Bool)

type Scan = | Corrupted (illegal: Nat) | Fine

def bad (scans: List Scan): List Scan := scans.filter (scan =>
  match scan with
    | Corrupted _ => True
    | _ => False)
```

```sw fixed
import Std (List, Nat)

type Scan = | Corrupted (illegal: Nat) | Fine

def bad (scans: List Scan): List Scan := scans.filter (matches | Corrupted _)
```
