# E-WALK-LEMMA: A lemma that can't be a walk family's lemma

A walk family relates one run of code, or two in lockstep, so its lemmas must be about a relation over one or two thunks `() → {e} a`; a relation over three is refused where the lemma is tagged, rather than walked silently as one run on its first thunk. A family also has exactly one done-lemma, one weaken-lemma and one bind lemma per first-premise relation, and a then-lemma's statement has to be the shape the walk hands values on with, so a second tag or a missing `∀` over the first premise's results is refused with the lemma already filed. Split the relation, or name the other lemma where it is wanted.

```sw broken
ability Ask where
  ask: Nat → {Ask} Nat

def Three (first second third: () → {Ask} Nat): Prop := True

@[walk.done]
theorem threeDone (x: Nat): Three (() => x) (() => x) (() => x) := byComputing
```

```sw fixed
ability Ask where
  ask: Nat → {Ask} Nat

def Two (first second: () → {Ask} Nat): Prop := (first, second) = (first, second)

@[walk.done]
theorem twoDone (x: Nat): Two (() => x) (() => x) := byComputing
```
