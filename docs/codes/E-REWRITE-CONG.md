# E-REWRITE-CONG: No congruence lemma for a rewrite inside a function argument

An occurrence that uses the variable of a function passed as an argument (`x * 1` in `total (x => x * 1) n`) can't be replaced by `J`, which would need function extensionality. `rewrite` goes there with the call's congruence lemma, found by name beside the function (`totalCong`), which turns an equation between the function's bodies into one between the two calls; a call with no such lemma, or with one that isn't a congruence lemma for it, is refused and the message names what it looked for. Write the lemma beside the function, or get the equation you need from a theorem about the call.

```sw broken
import Std (Nat)

def total (f: Nat → Nat): Nat → Nat
  | Zero => 0
  | Succ k => f (Succ k) + total f k

theorem bad (n: Nat): total (x => x * 1) n = total (x => x) n :=
  rewrite Nat.mulOne
```

```sw fixed
import Std (Nat)

def total (f: Nat → Nat): Nat → Nat
  | Zero => 0
  | Succ k => f (Succ k) + total f k

theorem good (n: Nat) (same: ∀ (f g: Nat → Nat) => total f n = total g n):
    total (x => x * 1) n = total (x => x) n :=
  same (x => x * 1) (x => x)
```
