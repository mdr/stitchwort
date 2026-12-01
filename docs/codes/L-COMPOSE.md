# L-COMPOSE: A lambda written as a function composition

A hint: a lambda `x => g (f x)`, with `x` used only there and no written parameter type, is the composition `g ∘ f`, and the deeper `x => h (g (f x))` is `h ∘ g ∘ f`. `Function.compose` is defined as that lambda, so the two terms are convertible, but they are not written alike and the fix `lint --fix=compose` moves the edited declaration's hash, so it is never applied unasked. Not `x => f x`, which is eta, nor a lambda whose side is a method call on `x` (`x => x.foo.bar` is `L-METHOD-SECTION`'s).
