# E-GUARD-ARMS: An absurd arm below an arm with a condition

An arm with a condition is checked as an `if`, and the arms below it then need a case split that the condition can't wait for; this happens with an absurd arm, `()`, below the conditioned one. Move the absurd arm above the arm with the condition.

```sw broken
type Empty: Type

def f: Nat → Empty → Nat
  | n, _ if n == 0 => 1
  | _, ()
```

```sw fixed
type Empty: Type

def f: Nat → Empty → Nat
  | _, ()
```
