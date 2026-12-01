# E-FIN-LITERAL: A numeral that can't be a `Fin`

A numeral is a `Fin n` only where `n` is a known number and the numeral is below it, since `Fin n` holds the numbers from 0 to n - 1. Write a number below the bound, give the bound so it is known, `(3: Fin 10)`, or build the value with `Fin.ofNatLt` and a proof that it is below.

```sw broken
import Std (Fin)

def small: Fin 5 := 7
```

```sw fixed
import Std (Fin)

def small: Fin 5 := 4
```
