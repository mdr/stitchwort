# E-EFFECT-ESCAPE: A result type that depends on an operation's result

The type of a value would mention what an operation answers when the program runs, which the type checker can't know. Use a value that doesn't come from an operation.

```sw broken
import Std (Bool, Nat)

ability Ask where
  ask: () → {Ask} Nat

def PayloadType: Nat → Type
  | 0 => Nat
  | Succ _ => Bool

def payload: (n: Nat) → PayloadType n
  | 0 => 0
  | Succ _ => True

def answered (): {Ask} Nat :=
  let answer := payload (ask ())
  0
```

```sw fixed
import Std (Bool, Nat)

ability Ask where
  ask: () → {Ask} Nat

def PayloadType: Nat → Type
  | 0 => Nat
  | Succ _ => Bool

def payload: (n: Nat) → PayloadType n
  | 0 => 0
  | Succ _ => True

def answered (): {Ask} Nat :=
  let answer := payload 1
  0
```
