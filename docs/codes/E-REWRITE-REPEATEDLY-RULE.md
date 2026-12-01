# E-REWRITE-REPEATEDLY-RULE: A rule that can't be used repeatedly

Each rule of a `rewrite repeatedly`, and of a rule set where it is declared, is checked before the rewrites start: its right side must not hold an instance of its left side, or every rewrite would make another place it fits, and its right side must not have an unknown that finding the left side leaves unsolved (`h: ∀ (x y: Nat) => f x = y + x` would put an unknown into the goal). The message says which, and how to write the rule so it can be used. Use the rule once with `rewrite`, giving it its arguments, or leave reordering a sum or product to `algebra` or `arithmetic`.

```sw broken
theorem bad ∀ (a b: Nat) (h: ∀ (x y: Nat) => x + y = y + x): a + b = b + a := rewrite repeatedly [h]
```

```sw fixed
theorem good ∀ (a b: Nat) (h: ∀ (x y: Nat) => x + y = y + x): a + b = b + a := rewrite h a b
```
