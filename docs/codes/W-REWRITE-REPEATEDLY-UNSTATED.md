# W-REWRITE-REPEATEDLY-UNSTATED: A proof that leans on what `rewrite repeatedly` left

What a set of rules leaves isn't fixed by the proof text, so a `then t` that depends on its exact form breaks far from the cause when a rule changes. State what is left, `then (t: P)` or a typed `let`, or end with a closer that doesn't depend on the form, such as `arithmetic` or `cases`. Where what is left is short, the warning writes it out.

That holds for a proof of each part too, `then (one, two)`. Where the parts are hypotheses, `then cases` finds them; otherwise state the whole, `then ((one, two): P)`.

```sw broken
import Std (List, Nat)

theorem unstated ∀ (xs ys: List Nat) (h: xs = ys): (xs ++ []) ++ [] = ys := rewrite repeatedly [List.appendNil] then h
```

```sw fixed
import Std (List, Nat)

theorem stated ∀ (xs ys: List Nat) (h: xs = ys): (xs ++ []) ++ [] = ys :=
  rewrite repeatedly [List.appendNil] then (h: xs = ys)
```
