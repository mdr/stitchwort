# E-DECREASING: A decreasing definition that can't be compiled

A definition with `decreasing` whose recursion can't be compiled: a call `auto` can't prove smaller, a call under a lambda, a measure with no header parameter, a mutual group, a proof that uses the equation of a `match` on a recursive call (`match found: f x with`), or an internal error.
