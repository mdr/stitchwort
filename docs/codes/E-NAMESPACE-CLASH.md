# E-NAMESPACE-CLASH: A namespace that is also a declaration in another

If namespace `P` declares something called `Q`, there can't also be a namespace `P.Q` (or a namespace inside it): the full name would mean both a declaration and a namespace. Rename one of them.
