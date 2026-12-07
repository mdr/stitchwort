# L-MATCH-LAMBDA: A lambda that is `match |`

A warning: a lambda that only matches on its parameters, `x => match x with | p => e`, is the clause lambda `match | p => e`. `lint --fix=match-lambda` writes it, which is the same term, so no hash moves.
