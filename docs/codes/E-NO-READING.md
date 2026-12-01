# E-NO-READING: A test fact that can't be taken apart

Matching a test fact or using `.read` takes it apart by its reading, a theorem marked `@[reading]` that says what the test means. This error says the fact has no reading, or reads as something that isn't an `∧` or an `∃`, so there are no parts to take. Match it by name, or use `.read` for the proposition.

```sw broken
import Std (Bool)

theorem both (a b: Bool) (ha: a) (hb: b): (a || b) = True := Both ha hb
```

```sw fixed
import Std (Bool)

theorem both (a b: Bool) (ha: a) (hb: b): (a && b) = True := Both ha hb
```
