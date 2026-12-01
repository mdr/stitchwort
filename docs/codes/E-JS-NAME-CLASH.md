# E-JS-NAME-CLASH: Two things crossing to JavaScript with one name

`@[js.name "…"]` chooses the name a constructor's tag, a record field's key or an enum member has in JavaScript, and two of them with one name clash. A field also can't be named `__proto__`, because assigning that key would set the object's prototype instead of making a property. Give each a different name.

```sw broken
type Shape =
  | @[js.name "ROUND"] Circle (radius: Nat)
  | @[js.name "ROUND"] Ring (inner: Nat) (outer: Nat)
```

```sw fixed
type Shape =
  | @[js.name "ROUND"] Circle (radius: Nat)
  | @[js.name "RING"] Ring (inner: Nat) (outer: Nat)
```
