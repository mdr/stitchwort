# E-PROOF-PRIVATE: A name a theorem's proof defines, used outside that proof

A theorem's proof is sealed: the `def`s and local theorems it writes are private to it, so `sumToZero.go` can't be named from another declaration. This keeps a proof's helpers from becoming part of what the theorem means to callers. To use the helper elsewhere, make it a top-level `def` or `theorem`; a local definition of an ordinary `def` isn't private, and can be named from outside.

```sw broken
import Std (Nat)

theorem sumToZero ∀ (n: Nat): n + 0 = n :=
  def go (m: Nat): Nat := m + 0
  let same: go n = n := byComputing
  same

theorem goOne: sumToZero.go 1 = 1 := byComputing
```

```sw fixed
import Std (Nat)

def go (m: Nat): Nat := m + 0

theorem goOne: go 1 = 1 := byComputing
```
