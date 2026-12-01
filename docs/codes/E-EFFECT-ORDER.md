# E-EFFECT-ORDER: A computation that needs a value given later

A computation runs once, where it is written, and this one's type needs a value that only a later argument gives, so running it in place would use an unknown. Name the later computation with `let` first, so its value is known when this one runs.

```sw broken
type Sized (n: Nat) = | MkSized (value: Nat)

def make [n: Nat] (): {IO} (Sized n) :=
  IO.print "making"
  MkSized 0

def say (n: Nat): {IO} Nat :=
  IO.print "n"
  n

def sized [n: Nat] (xs: Sized n) (k: Nat) (same: n = k): Nat := k

def main(): {IO} () :=
  let r := sized (make()) (say 2) byComputing
  IO.print "${r}"
```

```sw fixed
type Sized (n: Nat) = | MkSized (value: Nat)

def make [n: Nat] (): {IO} (Sized n) :=
  IO.print "making"
  MkSized 0

def say (n: Nat): {IO} Nat :=
  IO.print "n"
  n

def sized [n: Nat] (xs: Sized n) (k: Nat) (same: n = k): Nat := k

def main(): {IO} () :=
  let k := say 2
  let r := sized (make()) k byComputing
  IO.print "${r}"
```
