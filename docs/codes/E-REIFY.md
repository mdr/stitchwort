# E-REIFY: A computation `reify` can't take apart

`reify t` splits a computation into its `return` and its operations, so it needs a computation that finishes and whose row lists every ability: a `Partial` computation may not finish, a row variable (`{e}`) doesn't say what the abilities are, and an open row (`{Fail | e}`) may perform abilities it doesn't list. A computation that performs nothing is just its value, so it needs no `reify` either. Give the computation the row you mean, such as `() → {Fail} a`, or drop the `reify`.

```sw broken
theorem same (t: () → {e} a): Unit :=
  match reify t with
    | return x => Trivial
```

```sw fixed
import Std (Fail)

theorem same (t: () → {Fail} a): Unit :=
  match reify t with
    | return x => Trivial
    | Fail.stop msg, _ => Trivial
```
