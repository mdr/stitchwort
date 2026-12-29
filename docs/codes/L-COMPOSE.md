# L-COMPOSE: A lambda written as a function composition

A hint: a lambda `x => g (f x)`, with `x` used only there and no written parameter type, is the composition `g ∘ f`, and the deeper `x => h (g (f x))` is `h ∘ g ∘ f`. `Function.compose` is defined as that lambda, so the two terms are convertible, but they are not written alike and the fix `lint --fix=compose` moves the edited declaration's hash, so it is never applied unasked. Not `x => f x`, which is eta, nor the lambda a list comprehension lowers to (`[for x in xs => g (f x)]`: nobody wrote a lambda there), nor a lambda whose side is a method call on `x` (`x => x.foo.bar` is `L-METHOD-SECTION`'s). Nor a lambda whose parameter, result or the result of one of its calls is a proof, as in `holds => first.backward (second.backward holds)`: `Function.compose` is between types in `Type`, so the composition would be `E-UNIVERSE`. Nor one where a function is dependent, its result type mentioning its argument (`n => mk (idep n)` with `mk: (n: Nat) → Box n`): `Function.compose` takes non-dependent functions, so `mk ∘ idep` would be `E-TYPE-MISMATCH`. Nor one where an inner call gives a function, being given only some of its arguments: `x => day.map (add x)` shows that `map` adds `x`, which `day.map ∘ add` hides. It stays quiet where the rewrite would be circular or not defined yet: in the definition of `∘` itself, in a declaration it is built on, and in the library files and the core loaded before it (the hint names a library definition, which there is not available to write; SW-6839). It also stays quiet where the lambda builds a type (`x => ProofBox (p x)`): `Function.compose` is between values, and a type former used bare needs its argument. Nor where the functions perform less than the code around the lambda (`rows.map (row => double (view row))`, with a `view` that is `{Fail}`, in a program of `{Sql Shop, Fail}`): with `double ∘ view` the loop has `view`'s abilities and is moved as a whole, a different term to a proof (see `L-METHOD-SECTION`).

```sw broken
import Std (Nat)

def inc (n: Nat): Nat := n + 1

def double (n: Nat): Nat := n * 2

def both: Nat → Nat := n => double (inc n)
```

```sw fixed
import Std (Nat)

def inc (n: Nat): Nat := n + 1

def double (n: Nat): Nat := n * 2

def both: Nat → Nat := double ∘ inc
```
