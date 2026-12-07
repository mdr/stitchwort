# L-NAMED-ARGUMENTS: A call passing several literals by position

A hint: a call passing two or more `Nat`, `Int` or `Bool` literals by position reads better with the callee's parameter names written, `Parse.repeat (atLeast := 1) (atMost := 3) p`. Calls of a helper whose body only builds a value from its parameters, such as `at 3 4` for a position, are left alone. `lint --fix=named-arguments` names each literal argument; the term is the same.
