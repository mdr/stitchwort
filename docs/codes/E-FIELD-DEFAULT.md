# E-FIELD-DEFAULT: A default value on an interface's method

An interface's methods have no default values, since every instance gives every method. Give the method, with the value it defaults to, in each instance.

```sw broken
interface Describe (a: Type) = {
  describe: a → Text,
  name: Text := "thing"
}
```

```sw fixed
interface Describe (a: Type) = {
  describe: a → Text,
  name: Text
}
```
