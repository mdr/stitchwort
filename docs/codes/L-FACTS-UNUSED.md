# L-FACTS-UNUSED: An item of `facts` that no step uses

A warning: the `facts` list names a fact that no step of the proof reaches, so it only slows the search. Remove it from the list. There is no fix: the list is written by hand, and taking an item out is the author's call.

```sw broken
theorem lessTrans ∀ (a b c: Nat) (ab: a < b) (bc: b < c): a < c := arithmetic

theorem leftPart ∀ (a b: Prop) (h: a ∧ b): a := byFacts [lessTrans]
```

```sw fixed
theorem leftPart ∀ (a b: Prop) (h: a ∧ b): a := h.left
```
