# E-INSTANCE-HEAD: An instance head that isn't a type name applied to variables

An instance must be for the interface applied to a type name applied to distinct variables, like `Pretty (List a)`, so that two instances of one interface overlap exactly when they are for the same type name. A more specific type (`Pretty (List Nat)`), a synonym that unfolds to one, a type that isn't an interface, or a data type's `auto` parameter left out of the head (it must be written as a variable, `[ord := o]`) is refused; use a named alternative (a `def`), passed by name, for anything more specific. For an interface over a type constructor, the head is a type name with one argument left open: the name alone (`Functor Option`) or a lambda whose variable is one argument of the type and the others distinct variables (`Functor (a => Result a e)`); `Functor (a => List (List a))` and `Functor (a => List Nat)` are refused.

```sw broken
interface Pretty (a: Type) =
  { pretty: a → Text }

instance Pretty.instNats: Pretty (List Nat) :=
  { pretty = ns => "numbers" }
```

```sw fixed
interface Pretty (a: Type) =
  { pretty: a → Text }

instance Pretty.instList: Pretty (List a) :=
  { pretty = xs => "numbers" }
```
