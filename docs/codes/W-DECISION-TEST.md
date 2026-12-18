# W-DECISION-TEST: A `Decidable` instance that doesn't decide with the reading's test

An instance `Decidable P` decides a proposition `P` with a `Bool` test other than the one an `@[reading]` theorem says reads `P`. Then `if P` and `if test` are two different tests, so `rewrite` and `match h:` don't treat them alike. Write the decision with the reading's test, `holds = test`, and take its proofs from the reading.

The same check covers an equation `a = b` at a data type: if a test has an `@[reading]` that says it reads as `a = b`, a decision of `a = b` that tests with another function gets the warning too. A reading generated with a derived `DecEq` (`T.%sameReads`) is skipped, since its author can't write it another way.

```sw broken
import Std (Bool, Nat)

def Small (n: Nat): Prop := n < 10

def isSmall (n: Nat): Bool := Nat.leq (Succ n) 10

@[reading]
theorem isSmallReads ∀ (n: Nat): isSmall n ↔ Small n := { forward = h => h, backward = h => h }

def smallTest (n: Nat): Bool := Nat.leq (Succ n) 10

instance decSmall (n: Nat): Decidable (Small n) := { holds = smallTest n, sound = h => h, complete = h => h }
```

```sw fixed
import Std (Bool, Nat)

def Small (n: Nat): Prop := n < 10

def isSmall (n: Nat): Bool := Nat.leq (Succ n) 10

@[reading]
theorem isSmallReads ∀ (n: Nat): isSmall n ↔ Small n := { forward = h => h, backward = h => h }

instance decSmall (n: Nat): Decidable (Small n) :=
  { holds = isSmall n, sound = (isSmallReads n).forward, complete = (isSmallReads n).backward }
```

For an equation, the warning is the same:

```sw broken
import Std (Bool)

type Level = | Low | High

def levelSame (a b: Level): Bool := match a, b with
  | Low, Low => True
  | High, High => True
  | _, _ => False

@[reading]
theorem levelSameReads ∀ (a b: Level): levelSame a b ↔ a = b := {
  forward = h =>
    match a, b with
      | Low, Low => byComputing
      | High, High => byComputing,
  backward = h =>
    J
      (y q => levelSame a y = True)
      (match a with
        | Low => byComputing
        | High => byComputing)
      h
}

def levelOther (a b: Level): Bool := levelSame a b

instance decLevel (a b: Level): Decidable (a = b) := {
  holds = levelOther a b,
  sound = h => (levelSameReads a b).forward h,
  complete = h => (levelSameReads a b).backward h
}
```

```sw fixed
import Std (Bool)

type Level = | Low | High

def levelSame (a b: Level): Bool := match a, b with
  | Low, Low => True
  | High, High => True
  | _, _ => False

@[reading]
theorem levelSameReads ∀ (a b: Level): levelSame a b ↔ a = b := {
  forward = h =>
    match a, b with
      | Low, Low => byComputing
      | High, High => byComputing,
  backward = h =>
    J
      (y q => levelSame a y = True)
      (match a with
        | Low => byComputing
        | High => byComputing)
      h
}

instance decLevel (a b: Level): Decidable (a = b) := {
  holds = levelSame a b,
  sound = h => (levelSameReads a b).forward h,
  complete = h => (levelSameReads a b).backward h
}
```
