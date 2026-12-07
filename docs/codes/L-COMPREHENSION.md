# L-COMPREHENSION: A nested `flatMap` that is a list comprehension

A hint: a `flatMap` whose lambda's body is a `map`, `flatMap` or `filterMap` over a lambda, to any depth, in the shape a list comprehension lowers to, is better written as one: `[for p in xs, q in ys => e]`. A conditional that only guards becomes `if c`, a `match some` becomes `some p in xs`, and a final `flatMap` over other work becomes a spread `=> ..body`. The two are the same term, so `lint --fix=comprehension` keeps every hash.
