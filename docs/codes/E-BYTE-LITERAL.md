# E-BYTE-LITERAL: A number pattern too large for a `Byte`

A number pattern on a `Byte` matches the byte with that value, and a byte's value is from 0 to 255. A larger number could never match, so it is refused where it stands. Write a number up to 255, or match the number itself (`byte.value`, a `Nat`) if that is what the arm means.

```sw broken
import Std (Byte)

def name: Byte → Text
  | 256 => "the last byte"
  | _ => "another byte"
```

```sw fixed
import Std (Byte)

def name: Byte → Text
  | 255 => "the last byte"
  | _ => "another byte"
```
