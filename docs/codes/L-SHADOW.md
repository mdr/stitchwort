# L-SHADOW: A binder that hides a local of the same definition

A hint: a lambda parameter, a `match` or pattern binder, a comprehension variable or a `let` that hides another local of the same definition, `let n := n + 1` included, reads as one name for two things. Give the inner one its own name. A lambda parameter in a theorem's proof is exempt: it restates a program's function or a statement's variables, named as those are (D3815).
