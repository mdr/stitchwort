# E-WALK: A walk that doesn't know what it proves, or a goal no family reads

`byWalking` proves a statement `R … (() => f x) post` about effectful code, where `R` is a family declared by `@[walk.done]`, `@[walk.weaken]` and `@[walk.bind]` lemmas, and it gets the code and the post out of that statement: it needs to be checked against one. A walk in a `let` whose type isn't written has no goal to read, and a walk against a goal of any other shape is refused with the goal shown and, when no family is loaded, what declares one. Ascribe the walk (`(byWalking [] : R …)`), or give the statement in a signature where a family is in scope.

```sw broken
def total (n: Nat): Nat :=
  let p := byWalking []
  p
```

```sw fixed
ability Ask where
  ask: Nat → {Ask} Nat

def Mine (p: () → {Ask} a) (post: a → Prop): Prop := (p, post) = (p, post)

@[walk.done]
theorem mineDone ∀ [x: a] [holds: a → Prop]: Mine (() => x) holds := byComputing

def two(): {Ask} Nat := Ask.ask 2

@[walk]
theorem twoWalks: Mine (() => two()) (n => True) := byComputing

theorem twoWalked: Mine (() => two()) (n => True) := byWalking []
```
