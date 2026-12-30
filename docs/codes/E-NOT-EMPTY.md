# E-NOT-EMPTY: An absurd pattern for a type that isn't shown to have no values

The pattern `()` says the argument can't exist. It is only accepted where the checker finds that by itself: for a type with no constructors, an indexed type none of whose constructors fits, or an equation whose sides compute to different constructors or different literals (`"a" = "b"`). The error says that the type has values only where it surely has one.

```sw broken
def wrong: Nat → Nat
  | ()
```

```sw fixed
def wrong: Nat → Nat
  | n => n
```

A type may have no values though the checker can't tell, as `n = Succ n` hasn't. Then name the argument and prove the case from it: `| h => arithmetic`.
